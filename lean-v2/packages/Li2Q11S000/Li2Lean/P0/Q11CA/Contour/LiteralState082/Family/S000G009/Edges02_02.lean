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
def q11EdgeS000G009082P02U : Rat := ((2382956848147320320389 : Rat) / 1250066367045031805000)
def q11EdgeS000G009082P02LogArgument : Rat := ((5678918384408275147413371424543517609111321 : Rat) / 1562665922017164178753632733461558025000000)
def q11EdgeS000G009082P02AtanArgument : Rat := ((2382956848147320320389 : Rat) / 20857715025000000000)
theorem q11EdgeS000G009082P02U_exact : q11EdgeS000G009082X - pinnedEdge 2 = q11EdgeS000G009082P02U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007990031669836222889 : Int) * 32 - (16 : Int) * 1250066367045031805000) * (1250066367045031805000 : Int) = (2382956848147320320389 : Int) * 1250066367045031805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G009082X - pinnedEdge 2) = N3.frac (2382956848147320320389) (1250066367045031805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082P02U = N3.frac (2382956848147320320389) (1250066367045031805000) := rfl
  have hInt9 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2382956848147320320389 : Int) * 1250066367045031805000 = (2382956848147320320389 : Int) * 1250066367045031805000 := rfl
  have hBridge12 : (q11EdgeS000G009082X - pinnedEdge 2) = q11EdgeS000G009082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G009082P02LogArgument_exact : q11EdgeS000G009082P02U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082P02LogArgument := by
  have hBridge1 : q11EdgeS000G009082P02U = N3.frac (2382956848147320320389) (1250066367045031805000) := rfl
  have hInt2 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382956848147320320389 : Int) * (2382956848147320320389 : Int) * (1562665922017164178753632733461558025000000 : Int) = (5678483340132211036662746424543517609111321 : Int) * 1250066367045031805000 * 1250066367045031805000 := rfl
  have hBridge6 : (q11EdgeS000G009082P02U * q11EdgeS000G009082P02U) = N3.frac (5678483340132211036662746424543517609111321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P02U ^ 2) = (q11EdgeS000G009082P02U * q11EdgeS000G009082P02U) := pow_two q11EdgeS000G009082P02U
  have hBridge8 : (q11EdgeS000G009082P02U ^ 2) = N3.frac (5678483340132211036662746424543517609111321) (1562665922017164178753632733461558025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5678483340132211036662746424543517609111321 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 1562665922017164178753632733461558025000000) * (1562665922017164178753632733461558025000000 : Int) = (5678918384408275147413371424543517609111321 : Int) * 1562665922017164178753632733461558025000000 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082P02U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (5678918384408275147413371424543517609111321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082P02LogArgument = N3.frac (5678918384408275147413371424543517609111321) (1562665922017164178753632733461558025000000) := rfl
  have hInt23 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5678918384408275147413371424543517609111321 : Int) * 1562665922017164178753632733461558025000000 = (5678918384408275147413371424543517609111321 : Int) * 1562665922017164178753632733461558025000000 := rfl
  have hBridge26 : ((q11EdgeS000G009082P02U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082P02AtanArgument_exact : q11EdgeS000G009082P02U / q11EdgeS000G009082Y = q11EdgeS000G009082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G009082P02U = N3.frac (2382956848147320320389) (1250066367045031805000) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2382956848147320320389 : Int) * 250013273409006361 * (20857715025000000000 : Int) = (2382956848147320320389 : Int) * 1250066367045031805000 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082P02U / q11EdgeS000G009082Y) = N3.frac (2382956848147320320389) (20857715025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082P02AtanArgument = N3.frac (2382956848147320320389) (20857715025000000000) := rfl
  have hInt10 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2382956848147320320389 : Int) * 20857715025000000000 = (2382956848147320320389 : Int) * 20857715025000000000 := rfl
  have hBridge13 : (q11EdgeS000G009082P02U / q11EdgeS000G009082Y) = q11EdgeS000G009082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082P02LogK : Int := 2
def q11EdgeS000G009082P02LogDown : Rat := ((499469904993 : Rat) / 549755813888)
def q11EdgeS000G009082P02LogUp : Rat := ((998939809987 : Rat) / 1099511627776)
def q11EdgeS000G009082P02LogY : Rat := ((-50285908895 : Rat) / 1049225718881)
theorem q11EdgeS000G009082P02LogK_exact : logRed q11EdgeS000G009082P02LogArgument = q11EdgeS000G009082P02LogK := by
  have hBridge1 : q11EdgeS000G009082P02LogArgument = N3.frac (5678918384408275147413371424543517609111321) (1562665922017164178753632733461558025000000) := rfl
  have hInt2 : (1562665922017164178753632733461558025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-606603696705642213893989972869310945376919 : Int) * 5678918384408275147413371424543517609111321 + (2204471753517803449909953453801020334478999 : Int) * 1562665922017164178753632733461558025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082P02LogArgument.num = (5678918384408275147413371424543517609111321 : Int) ∧ q11EdgeS000G009082P02LogArgument.den = (1562665922017164178753632733461558025000000 : Nat) := N3.canonical hInt2 (-606603696705642213893989972869310945376919) (2204471753517803449909953453801020334478999) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5678918384408275147413371424543517609111321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5678918384408275147413371424543517609111321 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5678918384408275147413371424543517609111321 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562665922017164178753632733461558025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562665922017164178753632733461558025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562665922017164178753632733461558025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250663688068656715014530933846232100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5678918384408275147413371424543517609111321 : Int) * 1 * (6250663688068656715014530933846232100000000 : Int) = (5678918384408275147413371424543517609111321 : Int) * 1562665922017164178753632733461558025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G009082P02LogArgument / pow2z (2 : Int)) = N3.frac (5678918384408275147413371424543517609111321) (6250663688068656715014530933846232100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6250663688068656715014530933846232100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250663688068656715014530933846232099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5678918384408275147413371424543517609111321 : Int) * 3 ≤ (4 : Int) * 6250663688068656715014530933846232100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7965899599049801417818009461754375572666037 rfl
  have hBridge42 : (q11EdgeS000G009082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6250663688068656715014530933846232100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250663688068656715014530933846232099999999 rfl
  have hInt45 : (2 : Int) * 6250663688068656715014530933846232100000000 ≤ (5678918384408275147413371424543517609111321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4535427777087512012211052405938088627333963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G009082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G009082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5678918384408275147413371424543517609111321 : Int) - (Nat.log2 1562665922017164178753632733461558025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G009082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G009082P02LogDown_exact : rdn (q11EdgeS000G009082P02LogArgument / pow2z q11EdgeS000G009082P02LogK) = q11EdgeS000G009082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G009082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P02LogArgument = N3.frac (5678918384408275147413371424543517609111321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250663688068656715014530933846232100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5678918384408275147413371424543517609111321 : Int) * 1 * (6250663688068656715014530933846232100000000 : Int) = (5678918384408275147413371424543517609111321 : Int) * 1562665922017164178753632733461558025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P02LogArgument / pow2z q11EdgeS000G009082P02LogK) = N3.frac (5678918384408275147413371424543517609111321) (6250663688068656715014530933846232100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250663688068656715014530933846232100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998939809986 : Int) * 6250663688068656715014530933846232100000000 ≤ (5678918384408275147413371424543517609111321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2100791678083886662652774026854490899652096 rfl
  have hInt18 : (5678918384408275147413371424543517609111321 : Int) * 1099511627776 < ((998939809986 : Int)+1) * 6250663688068656715014530933846232100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4149872009984770052361756906991741200347903 rfl
  have hBridge19 : (rdn (q11EdgeS000G009082P02LogArgument / pow2z q11EdgeS000G009082P02LogK)) = N3.frac (998939809986) 1099511627776 := root129_rdn_cert (998939809986 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P02LogDown = N3.frac (499469904993) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998939809986 : Int) * 549755813888 = (499469904993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G009082P02LogArgument / pow2z q11EdgeS000G009082P02LogK)) = q11EdgeS000G009082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P02LogUp_exact : rup (q11EdgeS000G009082P02LogArgument / pow2z q11EdgeS000G009082P02LogK) = q11EdgeS000G009082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G009082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P02LogArgument = N3.frac (5678918384408275147413371424543517609111321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250663688068656715014530933846232100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5678918384408275147413371424543517609111321 : Int) * 1 * (6250663688068656715014530933846232100000000 : Int) = (5678918384408275147413371424543517609111321 : Int) * 1562665922017164178753632733461558025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P02LogArgument / pow2z q11EdgeS000G009082P02LogK) = N3.frac (5678918384408275147413371424543517609111321) (6250663688068656715014530933846232100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250663688068656715014530933846232100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998939809987 : Int)-1) * 6250663688068656715014530933846232100000000 < (5678918384408275147413371424543517609111321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2100791678083886662652774026854490899652095 rfl
  have hInt18 : (5678918384408275147413371424543517609111321 : Int) * 1099511627776 ≤ (998939809987 : Int) * 6250663688068656715014530933846232100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4149872009984770052361756906991741200347904 rfl
  have hBridge19 : (rup (q11EdgeS000G009082P02LogArgument / pow2z q11EdgeS000G009082P02LogK)) = N3.frac (998939809987) 1099511627776 := root129_rup_cert (998939809987 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P02LogUp = N3.frac (998939809987) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998939809987 : Int) * 1099511627776 = (998939809987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G009082P02LogArgument / pow2z q11EdgeS000G009082P02LogK)) = q11EdgeS000G009082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P02LogY_exact : logCoordinate q11EdgeS000G009082P02LogDown = q11EdgeS000G009082P02LogY := by
  have hBridge1 : q11EdgeS000G009082P02LogDown = N3.frac (499469904993) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((499469904993 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-50285908895 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082P02LogDown - (1 : Rat)) = N3.frac (-50285908895) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((499469904993 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1049225718881 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082P02LogDown + (1 : Rat)) = N3.frac (1049225718881) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50285908895 : Int) * 549755813888 * (1049225718881 : Int) = (-50285908895 : Int) * 549755813888 * (1049225718881 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082P02LogDown - (1 : Rat)) / (q11EdgeS000G009082P02LogDown + (1 : Rat))) = N3.frac (-50285908895) (1049225718881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082P02LogDown = ((q11EdgeS000G009082P02LogDown - (1 : Rat)) / (q11EdgeS000G009082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082P02LogDown = N3.frac (-50285908895) (1049225718881) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082P02LogY = N3.frac (-50285908895) (1049225718881) := rfl
  have hInt23 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50285908895 : Int) * 1049225718881 = (-50285908895 : Int) * 1049225718881 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082P02LogDown = q11EdgeS000G009082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082P02LogH0 : Rat := ((1121386599265044374632427547903850459011957092989205458524751572134449475271704306169448852808842756231993961260189524511868 : Rat) / 1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093)
def q11EdgeS000G009082P02LogH1 : Rat := ((339752379423713277928047329978550347118769186195315904940606788431150966216359811658100355426938311 : Rat) / 1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013)
def q11EdgeS000G009082P02LogH2 : Rat := ((926104580915472034552287517608998303694051937552166489751123409188701216608 : Rat) / 4622924539339169206451030897427654176443502683673523445864248294601870558665)
def q11EdgeS000G009082P02LogH3 : Rat := ((120195317303460706746734533746518209498498116378479 : Rat) / 839863959231637388166377565325521131278740110195253)
def q11EdgeS000G009082P02LogH4 : Rat := ((12132378754475429799902996 : Rat) / 108986586306973772749323939)
def q11EdgeS000G009082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P02LogP1 : Rat := ((2528672633396240121025 : Rat) / 1100874609161351239892161)
def q11EdgeS000G009082P02LogP2 : Rat := ((6394185286887075789422057051159906647050625 : Rat) / 1211924905096157847281930108694835687270909249921)
def q11EdgeS000G009082P02LogP3 : Rat := ((16168801347816235062040835808141680145987761629500666609301890625 : Rat) / 1334177356230640463622231139228760224081818956327135193611615669437769281)
def q11EdgeS000G009082P02LogP4 : Rat := ((40885605483043155717365606736937214335908910606838851446440789406184723157011312890625 : Rat) / 1468761975592331204873561641987151822165440149550412108611456532656089841576417283146758838506241)
def q11EdgeS000G009082P02LogP5 : Rat := ((103386311684806490685241316217880432838084688578643738035997022116145325089619041565163842462700392587890625 : Rat) / 1616922765831261724431963618771145554598719454613612243781748279256374934183920048669688836925253582111447406703165476801)
def q11EdgeS000G009082P02LogP6 : Rat := ((261430137025144099550855228843878870103362510121886149860048068684334286854848968021517912597478832376729508242106419199462890625 : Rat) / 1780029217878581303937440071774068115323546518268783145902503567410074609895826138515270339888008189556345936581352709560623130524569921387256961)
theorem q11EdgeS000G009082P02LogH6_exact : hsum (q11EdgeS000G009082P02LogY ^ 2) 6 0 = q11EdgeS000G009082P02LogH6 := by
  have hBridge1 : q11EdgeS000G009082P02LogY = N3.frac (-50285908895) (1049225718881) := rfl
  have hInt2 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50285908895 : Int) * (-50285908895 : Int) * (1100874609161351239892161 : Int) = (2528672633396240121025 : Int) * 1049225718881 * 1049225718881 := rfl
  have hBridge6 : (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) = N3.frac (2528672633396240121025) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P02LogY ^ 2) = (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) := pow_two q11EdgeS000G009082P02LogY
  have hBridge8 : (q11EdgeS000G009082P02LogY ^ 2) = N3.frac (2528672633396240121025) (1100874609161351239892161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082P02LogH5_exact : hsum (q11EdgeS000G009082P02LogY ^ 2) 5 1 = q11EdgeS000G009082P02LogH5 := by
  have hBridge1 : q11EdgeS000G009082P02LogY = N3.frac (-50285908895) (1049225718881) := rfl
  have hInt2 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50285908895 : Int) * (-50285908895 : Int) * (1100874609161351239892161 : Int) = (2528672633396240121025 : Int) * 1049225718881 * 1049225718881 := rfl
  have hBridge6 : (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) = N3.frac (2528672633396240121025) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P02LogY ^ 2) = (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) := pow_two q11EdgeS000G009082P02LogY
  have hBridge8 : (q11EdgeS000G009082P02LogY ^ 2) = N3.frac (2528672633396240121025) (1100874609161351239892161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2528672633396240121025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1100874609161351239892161 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH6)) = q11EdgeS000G009082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P02LogY ^ 2) 5 0 q11EdgeS000G009082P02LogH6 q11EdgeS000G009082P02LogH5 q11EdgeS000G009082P02LogH6_exact hBridge32
theorem q11EdgeS000G009082P02LogH4_exact : hsum (q11EdgeS000G009082P02LogY ^ 2) 4 2 = q11EdgeS000G009082P02LogH4 := by
  have hBridge1 : q11EdgeS000G009082P02LogY = N3.frac (-50285908895) (1049225718881) := rfl
  have hInt2 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50285908895 : Int) * (-50285908895 : Int) * (1100874609161351239892161 : Int) = (2528672633396240121025 : Int) * 1049225718881 * 1049225718881 := rfl
  have hBridge6 : (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) = N3.frac (2528672633396240121025) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P02LogY ^ 2) = (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) := pow_two q11EdgeS000G009082P02LogY
  have hBridge8 : (q11EdgeS000G009082P02LogY ^ 2) = N3.frac (2528672633396240121025) (1100874609161351239892161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P02LogH4 = N3.frac (12132378754475429799902996) (108986586306973772749323939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12109620700774863638813771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2528672633396240121025 : Int) * (1 : Int) * (12109620700774863638813771 : Int) = (2528672633396240121025 : Int) * 1100874609161351239892161 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH5) = N3.frac (2528672633396240121025) (12109620700774863638813771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12109620700774863638813771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108986586306973772749323939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12109620700774863638813771 + (2528672633396240121025 : Int) * 9) * (108986586306973772749323939 : Int) = (12132378754475429799902996 : Int) * 9 * 12109620700774863638813771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH5)) = N3.frac (12132378754475429799902996) (108986586306973772749323939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108986586306973772749323939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108986586306973772749323939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12132378754475429799902996 : Int) * 108986586306973772749323939 = (12132378754475429799902996 : Int) * 108986586306973772749323939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH5)) = q11EdgeS000G009082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P02LogY ^ 2) 4 1 q11EdgeS000G009082P02LogH5 q11EdgeS000G009082P02LogH4 q11EdgeS000G009082P02LogH5_exact hBridge32
theorem q11EdgeS000G009082P02LogH3_exact : hsum (q11EdgeS000G009082P02LogY ^ 2) 3 3 = q11EdgeS000G009082P02LogH3 := by
  have hBridge1 : q11EdgeS000G009082P02LogY = N3.frac (-50285908895) (1049225718881) := rfl
  have hInt2 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50285908895 : Int) * (-50285908895 : Int) * (1100874609161351239892161 : Int) = (2528672633396240121025 : Int) * 1049225718881 * 1049225718881 := rfl
  have hBridge6 : (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) = N3.frac (2528672633396240121025) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P02LogY ^ 2) = (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) := pow_two q11EdgeS000G009082P02LogY
  have hBridge8 : (q11EdgeS000G009082P02LogY ^ 2) = N3.frac (2528672633396240121025) (1100874609161351239892161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P02LogH3 = N3.frac (120195317303460706746734533746518209498498116378479) (839863959231637388166377565325521131278740110195253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P02LogH4 = N3.frac (12132378754475429799902996) (108986586306973772749323939) := rfl
  have hInt19 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108986586306973772749323939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119980565604519626880911080760788733039820015742179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2528672633396240121025 : Int) * (12132378754475429799902996 : Int) * (119980565604519626880911080760788733039820015742179 : Int) = (30678814134439980831921855104210922668300090900 : Int) * 1100874609161351239892161 * 108986586306973772749323939 := rfl
  have hBridge23 : ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH4) = N3.frac (30678814134439980831921855104210922668300090900) (119980565604519626880911080760788733039820015742179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119980565604519626880911080760788733039820015742179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (839863959231637388166377565325521131278740110195253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119980565604519626880911080760788733039820015742179 + (30678814134439980831921855104210922668300090900 : Int) * 7) * (839863959231637388166377565325521131278740110195253 : Int) = (120195317303460706746734533746518209498498116378479 : Int) * 7 * 119980565604519626880911080760788733039820015742179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH4)) = N3.frac (120195317303460706746734533746518209498498116378479) (839863959231637388166377565325521131278740110195253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (839863959231637388166377565325521131278740110195253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (839863959231637388166377565325521131278740110195253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (120195317303460706746734533746518209498498116378479 : Int) * 839863959231637388166377565325521131278740110195253 = (120195317303460706746734533746518209498498116378479 : Int) * 839863959231637388166377565325521131278740110195253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH4)) = q11EdgeS000G009082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P02LogY ^ 2) 3 2 q11EdgeS000G009082P02LogH4 q11EdgeS000G009082P02LogH3 q11EdgeS000G009082P02LogH4_exact hBridge32
theorem q11EdgeS000G009082P02LogH2_exact : hsum (q11EdgeS000G009082P02LogY ^ 2) 2 4 = q11EdgeS000G009082P02LogH2 := by
  have hBridge1 : q11EdgeS000G009082P02LogY = N3.frac (-50285908895) (1049225718881) := rfl
  have hInt2 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50285908895 : Int) * (-50285908895 : Int) * (1100874609161351239892161 : Int) = (2528672633396240121025 : Int) * 1049225718881 * 1049225718881 := rfl
  have hBridge6 : (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) = N3.frac (2528672633396240121025) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P02LogY ^ 2) = (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) := pow_two q11EdgeS000G009082P02LogY
  have hBridge8 : (q11EdgeS000G009082P02LogY ^ 2) = N3.frac (2528672633396240121025) (1100874609161351239892161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P02LogH2 = N3.frac (926104580915472034552287517608998303694051937552166489751123409188701216608) (4622924539339169206451030897427654176443502683673523445864248294601870558665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P02LogH3 = N3.frac (120195317303460706746734533746518209498498116378479) (839863959231637388166377565325521131278740110195253) := rfl
  have hInt19 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (839863959231637388166377565325521131278740110195253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (924584907867833841290206179485530835288700536734704689172849658920374111733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2528672633396240121025 : Int) * (120195317303460706746734533746518209498498116378479 : Int) * (924584907867833841290206179485530835288700536734704689172849658920374111733 : Int) = (303934609527638652416267624693493681070280163492360115654750053665420975 : Int) * 1100874609161351239892161 * 839863959231637388166377565325521131278740110195253 := rfl
  have hBridge23 : ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH3) = N3.frac (303934609527638652416267624693493681070280163492360115654750053665420975) (924584907867833841290206179485530835288700536734704689172849658920374111733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (924584907867833841290206179485530835288700536734704689172849658920374111733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4622924539339169206451030897427654176443502683673523445864248294601870558665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 924584907867833841290206179485530835288700536734704689172849658920374111733 + (303934609527638652416267624693493681070280163492360115654750053665420975 : Int) * 5) * (4622924539339169206451030897427654176443502683673523445864248294601870558665 : Int) = (926104580915472034552287517608998303694051937552166489751123409188701216608 : Int) * 5 * 924584907867833841290206179485530835288700536734704689172849658920374111733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH3)) = N3.frac (926104580915472034552287517608998303694051937552166489751123409188701216608) (4622924539339169206451030897427654176443502683673523445864248294601870558665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4622924539339169206451030897427654176443502683673523445864248294601870558665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4622924539339169206451030897427654176443502683673523445864248294601870558665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (926104580915472034552287517608998303694051937552166489751123409188701216608 : Int) * 4622924539339169206451030897427654176443502683673523445864248294601870558665 = (926104580915472034552287517608998303694051937552166489751123409188701216608 : Int) * 4622924539339169206451030897427654176443502683673523445864248294601870558665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH3)) = q11EdgeS000G009082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P02LogY ^ 2) 2 3 q11EdgeS000G009082P02LogH3 q11EdgeS000G009082P02LogH2 q11EdgeS000G009082P02LogH3_exact hBridge32
theorem q11EdgeS000G009082P02LogH1_exact : hsum (q11EdgeS000G009082P02LogY ^ 2) 1 5 = q11EdgeS000G009082P02LogH1 := by
  have hBridge1 : q11EdgeS000G009082P02LogY = N3.frac (-50285908895) (1049225718881) := rfl
  have hInt2 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50285908895 : Int) * (-50285908895 : Int) * (1100874609161351239892161 : Int) = (2528672633396240121025 : Int) * 1049225718881 * 1049225718881 := rfl
  have hBridge6 : (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) = N3.frac (2528672633396240121025) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P02LogY ^ 2) = (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) := pow_two q11EdgeS000G009082P02LogY
  have hBridge8 : (q11EdgeS000G009082P02LogY ^ 2) = N3.frac (2528672633396240121025) (1100874609161351239892161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P02LogH1 = N3.frac (339752379423713277928047329978550347118769186195315904940606788431150966216359811658100355426938311) (1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P02LogH2 = N3.frac (926104580915472034552287517608998303694051937552166489751123409188701216608) (4622924539339169206451030897427654176443502683673523445864248294601870558665) := rfl
  have hInt19 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4622924539339169206451030897427654176443502683673523445864248294601870558665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2528672633396240121025 : Int) * (926104580915472034552287517608998303694051937552166489751123409188701216608 : Int) * (1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013 : Int) = (468363061884769602254590679518276198552511649170707851360329387594212812207419251199063731996640 : Int) * 1100874609161351239892161 * 4622924539339169206451030897427654176443502683673523445864248294601870558665 := rfl
  have hBridge23 : ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH2) = N3.frac (468363061884769602254590679518276198552511649170707851360329387594212812207419251199063731996640) (1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013 + (468363061884769602254590679518276198552511649170707851360329387594212812207419251199063731996640 : Int) * 3) * (1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013 : Int) = (339752379423713277928047329978550347118769186195315904940606788431150966216359811658100355426938311 : Int) * 3 * 1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH2)) = N3.frac (339752379423713277928047329978550347118769186195315904940606788431150966216359811658100355426938311) (1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (339752379423713277928047329978550347118769186195315904940606788431150966216359811658100355426938311 : Int) * 1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013 = (339752379423713277928047329978550347118769186195315904940606788431150966216359811658100355426938311 : Int) * 1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH2)) = q11EdgeS000G009082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P02LogY ^ 2) 1 4 q11EdgeS000G009082P02LogH2 q11EdgeS000G009082P02LogH1 q11EdgeS000G009082P02LogH2_exact hBridge32
theorem q11EdgeS000G009082P02LogH0_exact : hsum (q11EdgeS000G009082P02LogY ^ 2) 0 6 = q11EdgeS000G009082P02LogH0 := by
  have hBridge1 : q11EdgeS000G009082P02LogY = N3.frac (-50285908895) (1049225718881) := rfl
  have hInt2 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50285908895 : Int) * (-50285908895 : Int) * (1100874609161351239892161 : Int) = (2528672633396240121025 : Int) * 1049225718881 * 1049225718881 := rfl
  have hBridge6 : (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) = N3.frac (2528672633396240121025) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P02LogY ^ 2) = (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) := pow_two q11EdgeS000G009082P02LogY
  have hBridge8 : (q11EdgeS000G009082P02LogY ^ 2) = N3.frac (2528672633396240121025) (1100874609161351239892161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P02LogH0 = N3.frac (1121386599265044374632427547903850459011957092989205458524751572134449475271704306169448852808842756231993961260189524511868) (1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P02LogH1 = N3.frac (339752379423713277928047329978550347118769186195315904940606788431150966216359811658100355426938311) (1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013) := rfl
  have hInt19 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2528672633396240121025 : Int) * (339752379423713277928047329978550347118769186195315904940606788431150966216359811658100355426938311 : Int) * (1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093 : Int) = (859122543979999601076760095446589675044510941972173584000014609781645882247712441354488819642023828760908414895849088775 : Int) * 1100874609161351239892161 * 1017852049085485524977378217897096212760650023638435591267739377130670260212457177220703875084825013 := rfl
  have hBridge23 : ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH1) = N3.frac (859122543979999601076760095446589675044510941972173584000014609781645882247712441354488819642023828760908414895849088775) (1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093 + (859122543979999601076760095446589675044510941972173584000014609781645882247712441354488819642023828760908414895849088775 : Int) * 1) * (1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093 : Int) = (1121386599265044374632427547903850459011957092989205458524751572134449475271704306169448852808842756231993961260189524511868 : Int) * 1 * 1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH1)) = N3.frac (1121386599265044374632427547903850459011957092989205458524751572134449475271704306169448852808842756231993961260189524511868) (1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1121386599265044374632427547903850459011957092989205458524751572134449475271704306169448852808842756231993961260189524511868 : Int) * 1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093 = (1121386599265044374632427547903850459011957092989205458524751572134449475271704306169448852808842756231993961260189524511868 : Int) * 1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P02LogY ^ 2) * q11EdgeS000G009082P02LogH1)) = q11EdgeS000G009082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P02LogY ^ 2) 0 5 q11EdgeS000G009082P02LogH1 q11EdgeS000G009082P02LogH0 q11EdgeS000G009082P02LogH1_exact hBridge32
theorem q11EdgeS000G009082P02LogP0_exact : (q11EdgeS000G009082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P02LogP0 := by
  have hBridge1 : q11EdgeS000G009082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082P02LogP1_exact : (q11EdgeS000G009082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P02LogP1 := by
  have hBridge1 : q11EdgeS000G009082P02LogP1 = N3.frac (2528672633396240121025) (1100874609161351239892161) := rfl
  have hBridge2 : q11EdgeS000G009082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P02LogY = N3.frac (-50285908895) (1049225718881) := rfl
  have hInt4 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50285908895 : Int) * (-50285908895 : Int) * (1100874609161351239892161 : Int) = (2528672633396240121025 : Int) * 1049225718881 * 1049225718881 := rfl
  have hBridge8 : (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) = N3.frac (2528672633396240121025) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P02LogY ^ 2) = (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) := pow_two q11EdgeS000G009082P02LogY
  have hBridge10 : (q11EdgeS000G009082P02LogY ^ 2) = N3.frac (2528672633396240121025) (1100874609161351239892161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2528672633396240121025 : Int) * (1100874609161351239892161 : Int) = (2528672633396240121025 : Int) * 1 * 1100874609161351239892161 := rfl
  have hBridge15 : (q11EdgeS000G009082P02LogP0 * (q11EdgeS000G009082P02LogY ^ 2)) = N3.frac (2528672633396240121025) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2528672633396240121025 : Int) * 1100874609161351239892161 = (2528672633396240121025 : Int) * 1100874609161351239892161 := rfl
  have hBridge19 : (q11EdgeS000G009082P02LogP0 * (q11EdgeS000G009082P02LogY ^ 2)) = q11EdgeS000G009082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P02LogY ^ 2) 0 q11EdgeS000G009082P02LogP0 q11EdgeS000G009082P02LogP1 q11EdgeS000G009082P02LogP0_exact hBridge19
theorem q11EdgeS000G009082P02LogP2_exact : (q11EdgeS000G009082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P02LogP2 := by
  have hBridge1 : q11EdgeS000G009082P02LogP2 = N3.frac (6394185286887075789422057051159906647050625) (1211924905096157847281930108694835687270909249921) := rfl
  have hBridge2 : q11EdgeS000G009082P02LogP1 = N3.frac (2528672633396240121025) (1100874609161351239892161) := rfl
  have hBridge3 : q11EdgeS000G009082P02LogY = N3.frac (-50285908895) (1049225718881) := rfl
  have hInt4 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50285908895 : Int) * (-50285908895 : Int) * (1100874609161351239892161 : Int) = (2528672633396240121025 : Int) * 1049225718881 * 1049225718881 := rfl
  have hBridge8 : (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) = N3.frac (2528672633396240121025) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P02LogY ^ 2) = (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) := pow_two q11EdgeS000G009082P02LogY
  have hBridge10 : (q11EdgeS000G009082P02LogY ^ 2) = N3.frac (2528672633396240121025) (1100874609161351239892161) := hBridge9.trans hBridge8
  have hInt11 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1211924905096157847281930108694835687270909249921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2528672633396240121025 : Int) * (2528672633396240121025 : Int) * (1211924905096157847281930108694835687270909249921 : Int) = (6394185286887075789422057051159906647050625 : Int) * 1100874609161351239892161 * 1100874609161351239892161 := rfl
  have hBridge15 : (q11EdgeS000G009082P02LogP1 * (q11EdgeS000G009082P02LogY ^ 2)) = N3.frac (6394185286887075789422057051159906647050625) (1211924905096157847281930108694835687270909249921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1211924905096157847281930108694835687270909249921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1211924905096157847281930108694835687270909249921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6394185286887075789422057051159906647050625 : Int) * 1211924905096157847281930108694835687270909249921 = (6394185286887075789422057051159906647050625 : Int) * 1211924905096157847281930108694835687270909249921 := rfl
  have hBridge19 : (q11EdgeS000G009082P02LogP1 * (q11EdgeS000G009082P02LogY ^ 2)) = q11EdgeS000G009082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P02LogY ^ 2) 1 q11EdgeS000G009082P02LogP1 q11EdgeS000G009082P02LogP2 q11EdgeS000G009082P02LogP1_exact hBridge19
theorem q11EdgeS000G009082P02LogP3_exact : (q11EdgeS000G009082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P02LogP3 := by
  have hBridge1 : q11EdgeS000G009082P02LogP3 = N3.frac (16168801347816235062040835808141680145987761629500666609301890625) (1334177356230640463622231139228760224081818956327135193611615669437769281) := rfl
  have hBridge2 : q11EdgeS000G009082P02LogP2 = N3.frac (6394185286887075789422057051159906647050625) (1211924905096157847281930108694835687270909249921) := rfl
  have hBridge3 : q11EdgeS000G009082P02LogY = N3.frac (-50285908895) (1049225718881) := rfl
  have hInt4 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50285908895 : Int) * (-50285908895 : Int) * (1100874609161351239892161 : Int) = (2528672633396240121025 : Int) * 1049225718881 * 1049225718881 := rfl
  have hBridge8 : (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) = N3.frac (2528672633396240121025) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P02LogY ^ 2) = (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) := pow_two q11EdgeS000G009082P02LogY
  have hBridge10 : (q11EdgeS000G009082P02LogY ^ 2) = N3.frac (2528672633396240121025) (1100874609161351239892161) := hBridge9.trans hBridge8
  have hInt11 : (1211924905096157847281930108694835687270909249921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1334177356230640463622231139228760224081818956327135193611615669437769281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6394185286887075789422057051159906647050625 : Int) * (2528672633396240121025 : Int) * (1334177356230640463622231139228760224081818956327135193611615669437769281 : Int) = (16168801347816235062040835808141680145987761629500666609301890625 : Int) * 1211924905096157847281930108694835687270909249921 * 1100874609161351239892161 := rfl
  have hBridge15 : (q11EdgeS000G009082P02LogP2 * (q11EdgeS000G009082P02LogY ^ 2)) = N3.frac (16168801347816235062040835808141680145987761629500666609301890625) (1334177356230640463622231139228760224081818956327135193611615669437769281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1334177356230640463622231139228760224081818956327135193611615669437769281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1334177356230640463622231139228760224081818956327135193611615669437769281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16168801347816235062040835808141680145987761629500666609301890625 : Int) * 1334177356230640463622231139228760224081818956327135193611615669437769281 = (16168801347816235062040835808141680145987761629500666609301890625 : Int) * 1334177356230640463622231139228760224081818956327135193611615669437769281 := rfl
  have hBridge19 : (q11EdgeS000G009082P02LogP2 * (q11EdgeS000G009082P02LogY ^ 2)) = q11EdgeS000G009082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P02LogY ^ 2) 2 q11EdgeS000G009082P02LogP2 q11EdgeS000G009082P02LogP3 q11EdgeS000G009082P02LogP2_exact hBridge19
theorem q11EdgeS000G009082P02LogP4_exact : (q11EdgeS000G009082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P02LogP4 := by
  have hBridge1 : q11EdgeS000G009082P02LogP4 = N3.frac (40885605483043155717365606736937214335908910606838851446440789406184723157011312890625) (1468761975592331204873561641987151822165440149550412108611456532656089841576417283146758838506241) := rfl
  have hBridge2 : q11EdgeS000G009082P02LogP3 = N3.frac (16168801347816235062040835808141680145987761629500666609301890625) (1334177356230640463622231139228760224081818956327135193611615669437769281) := rfl
  have hBridge3 : q11EdgeS000G009082P02LogY = N3.frac (-50285908895) (1049225718881) := rfl
  have hInt4 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50285908895 : Int) * (-50285908895 : Int) * (1100874609161351239892161 : Int) = (2528672633396240121025 : Int) * 1049225718881 * 1049225718881 := rfl
  have hBridge8 : (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) = N3.frac (2528672633396240121025) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P02LogY ^ 2) = (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) := pow_two q11EdgeS000G009082P02LogY
  have hBridge10 : (q11EdgeS000G009082P02LogY ^ 2) = N3.frac (2528672633396240121025) (1100874609161351239892161) := hBridge9.trans hBridge8
  have hInt11 : (1334177356230640463622231139228760224081818956327135193611615669437769281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1468761975592331204873561641987151822165440149550412108611456532656089841576417283146758838506241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16168801347816235062040835808141680145987761629500666609301890625 : Int) * (2528672633396240121025 : Int) * (1468761975592331204873561641987151822165440149550412108611456532656089841576417283146758838506241 : Int) = (40885605483043155717365606736937214335908910606838851446440789406184723157011312890625 : Int) * 1334177356230640463622231139228760224081818956327135193611615669437769281 * 1100874609161351239892161 := rfl
  have hBridge15 : (q11EdgeS000G009082P02LogP3 * (q11EdgeS000G009082P02LogY ^ 2)) = N3.frac (40885605483043155717365606736937214335908910606838851446440789406184723157011312890625) (1468761975592331204873561641987151822165440149550412108611456532656089841576417283146758838506241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1468761975592331204873561641987151822165440149550412108611456532656089841576417283146758838506241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1468761975592331204873561641987151822165440149550412108611456532656089841576417283146758838506241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40885605483043155717365606736937214335908910606838851446440789406184723157011312890625 : Int) * 1468761975592331204873561641987151822165440149550412108611456532656089841576417283146758838506241 = (40885605483043155717365606736937214335908910606838851446440789406184723157011312890625 : Int) * 1468761975592331204873561641987151822165440149550412108611456532656089841576417283146758838506241 := rfl
  have hBridge19 : (q11EdgeS000G009082P02LogP3 * (q11EdgeS000G009082P02LogY ^ 2)) = q11EdgeS000G009082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P02LogY ^ 2) 3 q11EdgeS000G009082P02LogP3 q11EdgeS000G009082P02LogP4 q11EdgeS000G009082P02LogP3_exact hBridge19
theorem q11EdgeS000G009082P02LogP5_exact : (q11EdgeS000G009082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P02LogP5 := by
  have hBridge1 : q11EdgeS000G009082P02LogP5 = N3.frac (103386311684806490685241316217880432838084688578643738035997022116145325089619041565163842462700392587890625) (1616922765831261724431963618771145554598719454613612243781748279256374934183920048669688836925253582111447406703165476801) := rfl
  have hBridge2 : q11EdgeS000G009082P02LogP4 = N3.frac (40885605483043155717365606736937214335908910606838851446440789406184723157011312890625) (1468761975592331204873561641987151822165440149550412108611456532656089841576417283146758838506241) := rfl
  have hBridge3 : q11EdgeS000G009082P02LogY = N3.frac (-50285908895) (1049225718881) := rfl
  have hInt4 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50285908895 : Int) * (-50285908895 : Int) * (1100874609161351239892161 : Int) = (2528672633396240121025 : Int) * 1049225718881 * 1049225718881 := rfl
  have hBridge8 : (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) = N3.frac (2528672633396240121025) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P02LogY ^ 2) = (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) := pow_two q11EdgeS000G009082P02LogY
  have hBridge10 : (q11EdgeS000G009082P02LogY ^ 2) = N3.frac (2528672633396240121025) (1100874609161351239892161) := hBridge9.trans hBridge8
  have hInt11 : (1468761975592331204873561641987151822165440149550412108611456532656089841576417283146758838506241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1616922765831261724431963618771145554598719454613612243781748279256374934183920048669688836925253582111447406703165476801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40885605483043155717365606736937214335908910606838851446440789406184723157011312890625 : Int) * (2528672633396240121025 : Int) * (1616922765831261724431963618771145554598719454613612243781748279256374934183920048669688836925253582111447406703165476801 : Int) = (103386311684806490685241316217880432838084688578643738035997022116145325089619041565163842462700392587890625 : Int) * 1468761975592331204873561641987151822165440149550412108611456532656089841576417283146758838506241 * 1100874609161351239892161 := rfl
  have hBridge15 : (q11EdgeS000G009082P02LogP4 * (q11EdgeS000G009082P02LogY ^ 2)) = N3.frac (103386311684806490685241316217880432838084688578643738035997022116145325089619041565163842462700392587890625) (1616922765831261724431963618771145554598719454613612243781748279256374934183920048669688836925253582111447406703165476801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1616922765831261724431963618771145554598719454613612243781748279256374934183920048669688836925253582111447406703165476801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1616922765831261724431963618771145554598719454613612243781748279256374934183920048669688836925253582111447406703165476801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103386311684806490685241316217880432838084688578643738035997022116145325089619041565163842462700392587890625 : Int) * 1616922765831261724431963618771145554598719454613612243781748279256374934183920048669688836925253582111447406703165476801 = (103386311684806490685241316217880432838084688578643738035997022116145325089619041565163842462700392587890625 : Int) * 1616922765831261724431963618771145554598719454613612243781748279256374934183920048669688836925253582111447406703165476801 := rfl
  have hBridge19 : (q11EdgeS000G009082P02LogP4 * (q11EdgeS000G009082P02LogY ^ 2)) = q11EdgeS000G009082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P02LogY ^ 2) 4 q11EdgeS000G009082P02LogP4 q11EdgeS000G009082P02LogP5 q11EdgeS000G009082P02LogP4_exact hBridge19
theorem q11EdgeS000G009082P02LogP6_exact : (q11EdgeS000G009082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P02LogP6 := by
  have hBridge1 : q11EdgeS000G009082P02LogP6 = N3.frac (261430137025144099550855228843878870103362510121886149860048068684334286854848968021517912597478832376729508242106419199462890625) (1780029217878581303937440071774068115323546518268783145902503567410074609895826138515270339888008189556345936581352709560623130524569921387256961) := rfl
  have hBridge2 : q11EdgeS000G009082P02LogP5 = N3.frac (103386311684806490685241316217880432838084688578643738035997022116145325089619041565163842462700392587890625) (1616922765831261724431963618771145554598719454613612243781748279256374934183920048669688836925253582111447406703165476801) := rfl
  have hBridge3 : q11EdgeS000G009082P02LogY = N3.frac (-50285908895) (1049225718881) := rfl
  have hInt4 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50285908895 : Int) * (-50285908895 : Int) * (1100874609161351239892161 : Int) = (2528672633396240121025 : Int) * 1049225718881 * 1049225718881 := rfl
  have hBridge8 : (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) = N3.frac (2528672633396240121025) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P02LogY ^ 2) = (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) := pow_two q11EdgeS000G009082P02LogY
  have hBridge10 : (q11EdgeS000G009082P02LogY ^ 2) = N3.frac (2528672633396240121025) (1100874609161351239892161) := hBridge9.trans hBridge8
  have hInt11 : (1616922765831261724431963618771145554598719454613612243781748279256374934183920048669688836925253582111447406703165476801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1780029217878581303937440071774068115323546518268783145902503567410074609895826138515270339888008189556345936581352709560623130524569921387256961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103386311684806490685241316217880432838084688578643738035997022116145325089619041565163842462700392587890625 : Int) * (2528672633396240121025 : Int) * (1780029217878581303937440071774068115323546518268783145902503567410074609895826138515270339888008189556345936581352709560623130524569921387256961 : Int) = (261430137025144099550855228843878870103362510121886149860048068684334286854848968021517912597478832376729508242106419199462890625 : Int) * 1616922765831261724431963618771145554598719454613612243781748279256374934183920048669688836925253582111447406703165476801 * 1100874609161351239892161 := rfl
  have hBridge15 : (q11EdgeS000G009082P02LogP5 * (q11EdgeS000G009082P02LogY ^ 2)) = N3.frac (261430137025144099550855228843878870103362510121886149860048068684334286854848968021517912597478832376729508242106419199462890625) (1780029217878581303937440071774068115323546518268783145902503567410074609895826138515270339888008189556345936581352709560623130524569921387256961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1780029217878581303937440071774068115323546518268783145902503567410074609895826138515270339888008189556345936581352709560623130524569921387256961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1780029217878581303937440071774068115323546518268783145902503567410074609895826138515270339888008189556345936581352709560623130524569921387256961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (261430137025144099550855228843878870103362510121886149860048068684334286854848968021517912597478832376729508242106419199462890625 : Int) * 1780029217878581303937440071774068115323546518268783145902503567410074609895826138515270339888008189556345936581352709560623130524569921387256961 = (261430137025144099550855228843878870103362510121886149860048068684334286854848968021517912597478832376729508242106419199462890625 : Int) * 1780029217878581303937440071774068115323546518268783145902503567410074609895826138515270339888008189556345936581352709560623130524569921387256961 := rfl
  have hBridge19 : (q11EdgeS000G009082P02LogP5 * (q11EdgeS000G009082P02LogY ^ 2)) = q11EdgeS000G009082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P02LogY ^ 2) 5 q11EdgeS000G009082P02LogP5 q11EdgeS000G009082P02LogP6 q11EdgeS000G009082P02LogP5_exact hBridge19
def q11EdgeS000G009082P02LogPositive : QI := ⟨((709387036407 : Rat) / 549755813888), ((88673379551 : Rat) / 68719476736)⟩
theorem q11EdgeS000G009082P02LogPositive_exact : logPos q11EdgeS000G009082P02LogArgument q11EdgeS000G009082P02LogK = q11EdgeS000G009082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082P02LogArgument q11EdgeS000G009082P02LogK q11EdgeS000G009082P02LogDown q11EdgeS000G009082P02LogUp q11EdgeS000G009082P02LogY q11EdgeS000G009082P02LogH0 q11EdgeS000G009082P02LogP6 q11EdgeS000G009082P02LogPositive
    q11EdgeS000G009082P02LogDown_exact q11EdgeS000G009082P02LogUp_exact q11EdgeS000G009082P02LogY_exact q11EdgeS000G009082P02LogH0_exact q11EdgeS000G009082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P02LogDown = N3.frac (499469904993) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G009082P02LogUp = N3.frac (998939809987) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082P02LogY = N3.frac (-50285908895) (1049225718881) := rfl
  have hBridge7 : q11EdgeS000G009082P02LogH0 = N3.frac (1121386599265044374632427547903850459011957092989205458524751572134449475271704306169448852808842756231993961260189524511868) (1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093) := rfl
  have hBridge8 : q11EdgeS000G009082P02LogP6 = N3.frac (261430137025144099550855228843878870103362510121886149860048068684334286854848968021517912597478832376729508242106419199462890625) (1780029217878581303937440071774068115323546518268783145902503567410074609895826138515270339888008189556345936581352709560623130524569921387256961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (499469904993 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499469904992 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1049225718881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049225718880 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50285908895 : Int) * 1 < (0 : Int) * 1049225718881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50285908894 rfl
  have hBridge16 : q11EdgeS000G009082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G009082P02LogY) = N3.frac (50285908895) (1049225718881) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50285908895) (1049225718881))
  have hInt18 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1175686247288571761607748017250758240298204096687562238089071164436240028181886453876305364902773617376393910640183519073357434753518933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50285908895 : Int) * (1121386599265044374632427547903850459011957092989205458524751572134449475271704306169448852808842756231993961260189524511868 : Int) * (1175686247288571761607748017250758240298204096687562238089071164436240028181886453876305364902773617376393910640183519073357434753518933 : Int) = (-56389944366715895380898500786581272401579206093704228905812358658860947004493478111416091444707731690262741820120049820037163594265860 : Int) * 1049225718881 * 1120527476721064375031350787808403869336912582047233284940751557524667829389456593728094363989200732403233052845293675423093 := rfl
  have hBridge22 : (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogH0) = N3.frac (-56389944366715895380898500786581272401579206093704228905812358658860947004493478111416091444707731690262741820120049820037163594265860) (1175686247288571761607748017250758240298204096687562238089071164436240028181886453876305364902773617376393910640183519073357434753518933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1175686247288571761607748017250758240298204096687562238089071164436240028181886453876305364902773617376393910640183519073357434753518933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1175686247288571761607748017250758240298204096687562238089071164436240028181886453876305364902773617376393910640183519073357434753518933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-56389944366715895380898500786581272401579206093704228905812358658860947004493478111416091444707731690262741820120049820037163594265860 : Int) * (1175686247288571761607748017250758240298204096687562238089071164436240028181886453876305364902773617376393910640183519073357434753518933 : Int) = (-112779888733431790761797001573162544803158412187408457811624717317721894008986956222832182889415463380525483640240099640074327188531720 : Int) * 1 * 1175686247288571761607748017250758240298204096687562238089071164436240028181886453876305364902773617376393910640183519073357434753518933 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogH0)) = N3.frac (-112779888733431790761797001573162544803158412187408457811624717317721894008986956222832182889415463380525483640240099640074327188531720) (1175686247288571761607748017250758240298204096687562238089071164436240028181886453876305364902773617376393910640183519073357434753518933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1780029217878581303937440071774068115323546518268783145902503567410074609895826138515270339888008189556345936581352709560623130524569921387256961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1867652435757838646396166915158002855314208907537008595840651015053502575889793816705074804365052601718472381765093032228162005774958570400894341697896380641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50285908895 : Int) * (261430137025144099550855228843878870103362510121886149860048068684334286854848968021517912597478832376729508242106419199462890625 : Int) * (1867652435757838646396166915158002855314208907537008595840651015053502575889793816705074804365052601718472381765093032228162005774958570400894341697896380641 : Int) = (13146252052853762514261116456977669040433226417147682277424694182181136462507731294914818152487393371587196369520714998758869750902099609375 : Int) * 1049225718881 * 1780029217878581303937440071774068115323546518268783145902503567410074609895826138515270339888008189556345936581352709560623130524569921387256961 := rfl
  have hBridge32 : ((-q11EdgeS000G009082P02LogY) * q11EdgeS000G009082P02LogP6) = N3.frac (13146252052853762514261116456977669040433226417147682277424694182181136462507731294914818152487393371587196369520714998758869750902099609375) (1867652435757838646396166915158002855314208907537008595840651015053502575889793816705074804365052601718472381765093032228162005774958570400894341697896380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1049225718881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50285908895 : Int) * (-50285908895 : Int) * (1100874609161351239892161 : Int) = (2528672633396240121025 : Int) * 1049225718881 * 1049225718881 := rfl
  have hBridge37 : (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) = N3.frac (2528672633396240121025) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G009082P02LogY ^ 2) = (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogY) := pow_two q11EdgeS000G009082P02LogY
  have hBridge39 : (q11EdgeS000G009082P02LogY ^ 2) = N3.frac (2528672633396240121025) (1100874609161351239892161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1100874609161351239892161 - (2528672633396240121025 : Int) * 1) * (1100874609161351239892161 : Int) = (1098345936527954999771136 : Int) * 1 * 1100874609161351239892161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G009082P02LogY ^ 2)) = N3.frac (1098345936527954999771136) (1100874609161351239892161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1867652435757838646396166915158002855314208907537008595840651015053502575889793816705074804365052601718472381765093032228162005774958570400894341697896380641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1100874609161351239892161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1863362499770856054869259030244726007141518502499128219208181036795592047093821611154002408632617569005307832922999123222521931002210887901436508404885487616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1098345936527954999771136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13146252052853762514261116456977669040433226417147682277424694182181136462507731294914818152487393371587196369520714998758869750902099609375 : Int) * 1100874609161351239892161 * (1863362499770856054869259030244726007141518502499128219208181036795592047093821611154002408632617569005307832922999123222521931002210887901436508404885487616 : Int) = (13146252052853762514261116456977669040433226417147682277424694182181136462507731294914818152487393371587196369520714998758869750902099609375 : Int) * 1867652435757838646396166915158002855314208907537008595840651015053502575889793816705074804365052601718472381765093032228162005774958570400894341697896380641 * (1098345936527954999771136 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G009082P02LogY) * q11EdgeS000G009082P02LogP6) / ((1 : Rat) - (q11EdgeS000G009082P02LogY ^ 2))) = N3.frac (13146252052853762514261116456977669040433226417147682277424694182181136462507731294914818152487393371587196369520714998758869750902099609375) (1863362499770856054869259030244726007141518502499128219208181036795592047093821611154002408632617569005307832922999123222521931002210887901436508404885487616) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1863362499770856054869259030244726007141518502499128219208181036795592047093821611154002408632617569005307832922999123222521931002210887901436508404885487616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (931681249885428027434629515122363003570759251249564109604090518397796023546910805577001204316308784502653916461499561611260965501105443950718254202442743808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13146252052853762514261116456977669040433226417147682277424694182181136462507731294914818152487393371587196369520714998758869750902099609375 : Int) * (931681249885428027434629515122363003570759251249564109604090518397796023546910805577001204316308784502653916461499561611260965501105443950718254202442743808 : Int) = (13146252052853762514261116456977669040433226417147682277424694182181136462507731294914818152487393371587196369520714998758869750902099609375 : Int) * 1 * 1863362499770856054869259030244726007141518502499128219208181036795592047093821611154002408632617569005307832922999123222521931002210887901436508404885487616 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G009082P02LogY) * q11EdgeS000G009082P02LogP6) / ((1 : Rat) - (q11EdgeS000G009082P02LogY ^ 2)))) = N3.frac (13146252052853762514261116456977669040433226417147682277424694182181136462507731294914818152487393371587196369520714998758869750902099609375) (931681249885428027434629515122363003570759251249564109604090518397796023546910805577001204316308784502653916461499561611260965501105443950718254202442743808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G009082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G009082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G009082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G009082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998939809987 : Int) * 549755813888 - (499469904993 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G009082P02LogUp - q11EdgeS000G009082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998939809986 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (499469904993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (998939809986 : Int) = (1 : Int) * 1099511627776 * (499469904993 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G009082P02LogUp - q11EdgeS000G009082P02LogDown) / q11EdgeS000G009082P02LogDown) = N3.frac (1) (998939809986) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1175686247288571761607748017250758240298204096687562238089071164436240028181886453876305364902773617376393910640183519073357434753518933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (931681249885428027434629515122363003570759251249564109604090518397796023546910805577001204316308784502653916461499561611260965501105443950718254202442743808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-112779888733431790761797001573162544803158412187408457811624717317721894008986956222832182889415463380525483640240099640074327188531720 : Int) * 931681249885428027434629515122363003570759251249564109604090518397796023546910805577001204316308784502653916461499561611260965501105443950718254202442743808 - (13146252052853762514261116456977669040433226417147682277424694182181136462507731294914818152487393371587196369520714998758869750902099609375 : Int) * 1175686247288571761607748017250758240298204096687562238089071164436240028181886453876305364902773617376393910640183519073357434753518933) * (215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648 : Int) = (-20645222085406619844595858437789989187087582289135577817075076914472262986082981765787396740744393456649003685413593937987874279800773332613114694205655837945 : Int) * 1175686247288571761607748017250758240298204096687562238089071164436240028181886453876305364902773617376393910640183519073357434753518933 * 931681249885428027434629515122363003570759251249564109604090518397796023546910805577001204316308784502653916461499561611260965501105443950718254202442743808 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P02LogY) * q11EdgeS000G009082P02LogP6) / ((1 : Rat) - (q11EdgeS000G009082P02LogY ^ 2))))) = N3.frac (-20645222085406619844595858437789989187087582289135577817075076914472262986082981765787396740744393456649003685413593937987874279800773332613114694205655837945) (215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G009082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (102624115335242211502742489811547209656164830703091292056343512415833893508594701809066428278478302583748366690924834600544587626817396904285391197569024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-20645222085406619844595858437789989187087582289135577817075076914472262986082981765787396740744393456649003685413593937987874279800773332613114694205655837945 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648) * (102624115335242211502742489811547209656164830703091292056343512415833893508594701809066428278478302583748366690924834600544587626817396904285391197569024000000000000000000000 : Int) = (132422823374485884453073517315210727633280724105428957006550976069813927832090246988870372929197497587556919925430847813948578109470430983888213313140643377143664441396819891 : Int) * 215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P02LogY) * q11EdgeS000G009082P02LogP6) / ((1 : Rat) - (q11EdgeS000G009082P02LogY ^ 2))))) + ((q11EdgeS000G009082P02LogK : Rat) * L2.lo)) = N3.frac (132422823374485884453073517315210727633280724105428957006550976069813927832090246988870372929197497587556919925430847813948578109470430983888213313140643377143664441396819891) (102624115335242211502742489811547209656164830703091292056343512415833893508594701809066428278478302583748366690924834600544587626817396904285391197569024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1175686247288571761607748017250758240298204096687562238089071164436240028181886453876305364902773617376393910640183519073357434753518933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (931681249885428027434629515122363003570759251249564109604090518397796023546910805577001204316308784502653916461499561611260965501105443950718254202442743808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-112779888733431790761797001573162544803158412187408457811624717317721894008986956222832182889415463380525483640240099640074327188531720 : Int) * 931681249885428027434629515122363003570759251249564109604090518397796023546910805577001204316308784502653916461499561611260965501105443950718254202442743808 + (13146252052853762514261116456977669040433226417147682277424694182181136462507731294914818152487393371587196369520714998758869750902099609375 : Int) * 1175686247288571761607748017250758240298204096687562238089071164436240028181886453876305364902773617376393910640183519073357434753518933) * (215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648 : Int) = (-20645222085406613771027410019351707598451779165452481136924472192243050815874269598102351062172535206003017236237856264703151561230443906015289777435636306695 : Int) * 1175686247288571761607748017250758240298204096687562238089071164436240028181886453876305364902773617376393910640183519073357434753518933 * 931681249885428027434629515122363003570759251249564109604090518397796023546910805577001204316308784502653916461499561611260965501105443950718254202442743808 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P02LogY) * q11EdgeS000G009082P02LogP6) / ((1 : Rat) - (q11EdgeS000G009082P02LogY ^ 2))))) = N3.frac (-20645222085406613771027410019351707598451779165452481136924472192243050815874269598102351062172535206003017236237856264703151561230443906015289777435636306695) (215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998939809986 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20645222085406613771027410019351707598451779165452481136924472192243050815874269598102351062172535206003017236237856264703151561230443906015289777435636306695 : Int) * 998939809986 + (1 : Int) * 215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648) * (215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648 : Int) = (-20645222085191166987775724285350453790908276211925727179258069984560613431926737258977132047389211729882835522901398486842324483348491376642070891541158859527 : Int) * 215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648 * 998939809986 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P02LogY) * q11EdgeS000G009082P02LogP6) / ((1 : Rat) - (q11EdgeS000G009082P02LogY ^ 2))))) + ((q11EdgeS000G009082P02LogUp - q11EdgeS000G009082P02LogDown) / q11EdgeS000G009082P02LogDown)) = N3.frac (-20645222085191166987775724285350453790908276211925727179258069984560613431926737258977132047389211729882835522901398486842324483348491376642070891541158859527) (215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G009082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (102624115335242211502742489811547209656164830703091292056343512415833893508594701809066428278478302583748366690924834600544587626817396904285391197569024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20645222085191166987775724285350453790908276211925727179258069984560613431926737258977132047389211729882835522901398486842324483348491376642070891541158859527 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648) * (102624115335242211502742489811547209656164830703091292056343512415833893508594701809066428278478302583748366690924834600544587626817396904285391197569024000000000000000000000 : Int) = (132422823374588620381251623093850808631155034080669846720537705550552066113337068547970546143267748346177536227399579746391136353154005065993585917856948010056887628577114189 : Int) * 215218368723533874337399417993265853824845387038649309318544909749890881439336396088287278197067329220113054702606398732201283030755357552615916720764273819648 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P02LogY) * q11EdgeS000G009082P02LogP6) / ((1 : Rat) - (q11EdgeS000G009082P02LogY ^ 2))))) + ((q11EdgeS000G009082P02LogUp - q11EdgeS000G009082P02LogDown) / q11EdgeS000G009082P02LogDown)) + ((q11EdgeS000G009082P02LogK : Rat) * L2.hi)) = N3.frac (132422823374588620381251623093850808631155034080669846720537705550552066113337068547970546143267748346177536227399579746391136353154005065993585917856948010056887628577114189) (102624115335242211502742489811547209656164830703091292056343512415833893508594701809066428278478302583748366690924834600544587626817396904285391197569024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (102624115335242211502742489811547209656164830703091292056343512415833893508594701809066428278478302583748366690924834600544587626817396904285391197569024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418774072814 : Int) * 102624115335242211502742489811547209656164830703091292056343512415833893508594701809066428278478302583748366690924834600544587626817396904285391197569024000000000000000000000 ≤ (132422823374485884453073517315210727633280724105428957006550976069813927832090246988870372929197497587556919925430847813948578109470430983888213313140643377143664441396819891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59448639215552908865334453811747532390526346162733719183905332805676875995716055109421830806412573659596499484378945400685357872654849975313694060230827365747197503304892416 rfl
  have hInt115 : (132422823374485884453073517315210727633280724105428957006550976069813927832090246988870372929197497587556919925430847813948578109470430983888213313140643377143664441396819891 : Int) * 1099511627776 < ((1418774072814 : Int)+1) * 102624115335242211502742489811547209656164830703091292056343512415833893508594701809066428278478302583748366690924834600544587626817396904285391197569024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43175476119689302637408035999799677265638484540357572872438179610157017512878646699644597472065728924151867206545889199859229754162546928971697137338196634252802496695107583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P02LogY) * q11EdgeS000G009082P02LogP6) / ((1 : Rat) - (q11EdgeS000G009082P02LogY ^ 2))))) + ((q11EdgeS000G009082P02LogK : Rat) * L2.lo))) = N3.frac (1418774072814) 1099511627776 := root129_rdn_cert (1418774072814 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (102624115335242211502742489811547209656164830703091292056343512415833893508594701809066428278478302583748366690924834600544587626817396904285391197569024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418774072816 : Int)-1) * 102624115335242211502742489811547209656164830703091292056343512415833893508594701809066428278478302583748366690924834600544587626817396904285391197569024000000000000000000000 < (132422823374588620381251623093850808631155034080669846720537705550552066113337068547970546143267748346177536227399579746391136353154005065993585917856948010056887628577114189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69783871502498008079459353609469279464266422599686432956519480007314649759562989746290520555386965685810133287961388930354979535000758837649424484569974857139316688016113663 rfl
  have hInt119 : (132422823374588620381251623093850808631155034080669846720537705550552066113337068547970546143267748346177536227399579746391136353154005065993585917856948010056887628577114189 : Int) * 1099511627776 ≤ (1418774072816 : Int) * 102624115335242211502742489811547209656164830703091292056343512415833893508594701809066428278478302583748366690924834600544587626817396904285391197569024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32840243832744203423283136202077930191898408103404859099824032408519243749031712062775907723091336897938233402963445670189608091816638066635966712999049142860683311983886336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P02LogY) * q11EdgeS000G009082P02LogP6) / ((1 : Rat) - (q11EdgeS000G009082P02LogY ^ 2))))) + ((q11EdgeS000G009082P02LogUp - q11EdgeS000G009082P02LogDown) / q11EdgeS000G009082P02LogDown)) + ((q11EdgeS000G009082P02LogK : Rat) * L2.hi))) = N3.frac (1418774072816) 1099511627776 := root129_rup_cert (1418774072816 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G009082P02LogPositive.lo = N3.frac (709387036407) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G009082P02LogPositive.hi = N3.frac (88673379551) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418774072814 : Int) * 549755813888 = (709387036407 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P02LogY) * q11EdgeS000G009082P02LogP6) / ((1 : Rat) - (q11EdgeS000G009082P02LogY ^ 2))))) + ((q11EdgeS000G009082P02LogK : Rat) * L2.lo))) = q11EdgeS000G009082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418774072816 : Int) * 68719476736 = (88673379551 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G009082P02LogY * q11EdgeS000G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P02LogY) * q11EdgeS000G009082P02LogP6) / ((1 : Rat) - (q11EdgeS000G009082P02LogY ^ 2))))) + ((q11EdgeS000G009082P02LogUp - q11EdgeS000G009082P02LogDown) / q11EdgeS000G009082P02LogDown)) + ((q11EdgeS000G009082P02LogK : Rat) * L2.hi))) = q11EdgeS000G009082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G009082P02LogValue : QI := ⟨((709387036407 : Rat) / 549755813888), ((88673379551 : Rat) / 68719476736)⟩
theorem q11EdgeS000G009082P02LogValue_exact : logI q11EdgeS000G009082P02LogArgument = q11EdgeS000G009082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082P02LogArgument q11EdgeS000G009082P02LogK q11EdgeS000G009082P02LogPositive q11EdgeS000G009082P02LogValue q11EdgeS000G009082P02LogK_exact q11EdgeS000G009082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P02LogArgument = N3.frac (5678918384408275147413371424543517609111321) (1562665922017164178753632733461558025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562665922017164178753632733461558025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562665922017164178753632733461558024999999 rfl
  have hInt7 : (0 : Int) * 1562665922017164178753632733461558025000000 < (5678918384408275147413371424543517609111321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5678918384408275147413371424543517609111320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P02LogPositive.lo = N3.frac (709387036407) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G009082P02LogPositive.hi = N3.frac (88673379551) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G009082P02LogValue.lo = N3.frac (709387036407) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G009082P02LogValue.hi = N3.frac (88673379551) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (709387036407 : Int) * 549755813888 = (709387036407 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G009082P02LogPositive.lo = q11EdgeS000G009082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (88673379551 : Int) * 68719476736 = (88673379551 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G009082P02LogPositive.hi = q11EdgeS000G009082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082P02AtanMagnitude : Rat := ((2382956848147320320389 : Rat) / 20857715025000000000)
def q11EdgeS000G009082P02AtanReduced : Rat := ((20857715025000000000 : Rat) / 2382956848147320320389)
def q11EdgeS000G009082P02AtanRatio : Rat := ((20857715025000000000 : Rat) / 2382956848147320320389)
def q11EdgeS000G009082P02AtanDown : Rat := ((2405970991 : Rat) / 274877906944)
def q11EdgeS000G009082P02AtanUp : Rat := ((9623883965 : Rat) / 1099511627776)
def q11EdgeS000G009082P02AtanIndex : Nat := 0
theorem q11EdgeS000G009082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082P02AtanArgument = q11EdgeS000G009082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082P02AtanArgument = N3.frac (2382956848147320320389) (20857715025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt5 : (0 : Int) * 20857715025000000000 ≤ (2382956848147320320389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382956848147320320389 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082P02AtanMagnitude = N3.frac (2382956848147320320389) (20857715025000000000) := rfl
  have hInt8 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382956848147320320389 : Int) * 20857715025000000000 = (2382956848147320320389 : Int) * 20857715025000000000 := rfl
  have hBridge11 : q11EdgeS000G009082P02AtanArgument = q11EdgeS000G009082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082P02AtanMagnitude = q11EdgeS000G009082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G009082P02AtanMagnitude = N3.frac (2382956848147320320389) (20857715025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt5 : (1 : Int) * 20857715025000000000 < (2382956848147320320389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2362099133122320320388 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2382956848147320320389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382956848147320320389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 20857715025000000000 * (2382956848147320320389 : Int) = (20857715025000000000 : Int) * 1 * (2382956848147320320389 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082P02AtanMagnitude) = N3.frac (20857715025000000000) (2382956848147320320389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082P02AtanReduced = N3.frac (20857715025000000000) (2382956848147320320389) := rfl
  have hInt14 : (2382956848147320320389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2382956848147320320389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (20857715025000000000 : Int) * 2382956848147320320389 = (20857715025000000000 : Int) * 2382956848147320320389 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082P02AtanMagnitude) = q11EdgeS000G009082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082P02AtanIndex_exact : atIdx q11EdgeS000G009082P02AtanReduced = q11EdgeS000G009082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G009082P02AtanReduced = N3.frac (20857715025000000000) (2382956848147320320389) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2382956848147320320389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382956848147320320388 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (20857715025000000000 : Int) * 8 < (1 : Int) * 2382956848147320320389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2216095127947320320388 rfl
  have hBridge13 : q11EdgeS000G009082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082P02AtanIndex]
theorem q11EdgeS000G009082P02AtanRatio_exact : (q11EdgeS000G009082P02AtanReduced - (q11EdgeS000G009082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082P02AtanReduced * ((q11EdgeS000G009082P02AtanIndex : Rat) / 4)) = q11EdgeS000G009082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G009082P02AtanReduced = N3.frac (20857715025000000000) (2382956848147320320389) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2382956848147320320389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2382956848147320320389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((20857715025000000000 : Int) * 1 - (0 : Int) * 2382956848147320320389) * (2382956848147320320389 : Int) = (20857715025000000000 : Int) * 2382956848147320320389 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082P02AtanReduced - ((q11EdgeS000G009082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (20857715025000000000) (2382956848147320320389) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2382956848147320320389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20857715025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2382956848147320320389 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082P02AtanReduced * ((q11EdgeS000G009082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082P02AtanReduced * ((q11EdgeS000G009082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2382956848147320320389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2382956848147320320389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (20857715025000000000 : Int) * 1 * (2382956848147320320389 : Int) = (20857715025000000000 : Int) * 2382956848147320320389 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P02AtanReduced - ((q11EdgeS000G009082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P02AtanReduced * ((q11EdgeS000G009082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (20857715025000000000) (2382956848147320320389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082P02AtanRatio = N3.frac (20857715025000000000) (2382956848147320320389) := rfl
  have hInt35 : (2382956848147320320389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2382956848147320320389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (20857715025000000000 : Int) * 2382956848147320320389 = (20857715025000000000 : Int) * 2382956848147320320389 := rfl
  have hBridge38 : ((q11EdgeS000G009082P02AtanReduced - ((q11EdgeS000G009082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P02AtanReduced * ((q11EdgeS000G009082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082P02AtanDown_exact : rdn q11EdgeS000G009082P02AtanRatio = q11EdgeS000G009082P02AtanDown := by
  have hBridge1 : q11EdgeS000G009082P02AtanRatio = N3.frac (20857715025000000000) (2382956848147320320389) := rfl
  have hInt2 : 0 < (2382956848147320320389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9623883964 : Int) * 2382956848147320320389 ≤ (20857715025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1036703393436960658004 rfl
  have hInt4 : (20857715025000000000 : Int) * 1099511627776 < ((9623883964 : Int)+1) * 2382956848147320320389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1346253454710359662384 rfl
  have hBridge5 : (rdn q11EdgeS000G009082P02AtanRatio) = N3.frac (9623883964) 1099511627776 := root129_rdn_cert (9623883964 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P02AtanDown = N3.frac (2405970991) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9623883964 : Int) * 274877906944 = (2405970991 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082P02AtanRatio) = q11EdgeS000G009082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082P02AtanUp_exact : rup q11EdgeS000G009082P02AtanRatio = q11EdgeS000G009082P02AtanUp := by
  have hBridge1 : q11EdgeS000G009082P02AtanRatio = N3.frac (20857715025000000000) (2382956848147320320389) := rfl
  have hInt2 : 0 < (2382956848147320320389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9623883965 : Int)-1) * 2382956848147320320389 < (20857715025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1036703393436960658003 rfl
  have hInt4 : (20857715025000000000 : Int) * 1099511627776 ≤ (9623883965 : Int) * 2382956848147320320389 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1346253454710359662385 rfl
  have hBridge5 : (rup q11EdgeS000G009082P02AtanRatio) = N3.frac (9623883965) 1099511627776 := root129_rup_cert (9623883965 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P02AtanUp = N3.frac (9623883965) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9623883965 : Int) * 1099511627776 = (9623883965 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082P02AtanRatio) = q11EdgeS000G009082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082P02AtanH0 : Rat := ((8532779064776116096274944583964057937651107415231935243590414853710341718622389252813283570803138224888273344684150373 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G009082P02AtanH1 : Rat := ((37642694511399954387358914162288417135723387736156407554326900463045843070761761091512231582907 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G009082P02AtanH2 : Rat := ((298915531050958047537958604027584599286855928339510011802410066087504933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G009082P02AtanH3 : Rat := ((565156410044473907367843521711285408396692073215 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G009082P02AtanH4 : Rat := ((831084402717371755911767 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G009082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P02AtanP1 : Rat := ((5788696409533522081 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G009082P02AtanP2 : Rat := ((33509006121746289990098460068914570561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G009082P02AtanP3 : Rat := ((193973463423989560353071421346902466945100520545926057441 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G009082P02AtanP4 : Rat := ((1122853491267230338334057604433186013136971810496816630764090155607047854721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G009082P02AtanP5 : Rat := ((6499857973330796250209222354395846840966083771746081474810166862635435131605692386606333594401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G009082P02AtanP6 : Rat := ((37625704512697815774832679858372384968723354924649218557377335266464808926988812418061500848113198833074031468481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G009082P02AtanH6_exact : hsum (-q11EdgeS000G009082P02AtanDown ^ 2) 6 0 = q11EdgeS000G009082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G009082P02AtanDown = N3.frac (2405970991) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2405970991 : Int) * (2405970991 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5788696409533522081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P02AtanDown ^ 2) = (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) := pow_two q11EdgeS000G009082P02AtanDown
  have hBridge8 : (q11EdgeS000G009082P02AtanDown ^ 2) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P02AtanDown ^ 2)) = N3.frac (-5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082P02AtanH5_exact : hsum (-q11EdgeS000G009082P02AtanDown ^ 2) 5 1 = q11EdgeS000G009082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G009082P02AtanDown = N3.frac (2405970991) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2405970991 : Int) * (2405970991 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5788696409533522081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P02AtanDown ^ 2) = (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) := pow_two q11EdgeS000G009082P02AtanDown
  have hBridge8 : (q11EdgeS000G009082P02AtanDown ^ 2) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P02AtanDown ^ 2)) = N3.frac (-5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5788696409533522081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH6)) = q11EdgeS000G009082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P02AtanDown ^ 2) 5 0 q11EdgeS000G009082P02AtanH6 q11EdgeS000G009082P02AtanH5 q11EdgeS000G009082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9dbe3a8085a316c9 : q11EdgeS000G009082P02AtanH4 = N3.frac (831084402717371755911767) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P02AtanH4_exact : hsum (-q11EdgeS000G009082P02AtanDown ^ 2) 4 2 = q11EdgeS000G009082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G009082P02AtanDown = N3.frac (2405970991) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2405970991 : Int) * (2405970991 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5788696409533522081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P02AtanDown ^ 2) = (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) := pow_two q11EdgeS000G009082P02AtanDown
  have hBridge8 : (q11EdgeS000G009082P02AtanDown ^ 2) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P02AtanDown ^ 2)) = N3.frac (-5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P02AtanH4 = N3.frac (831084402717371755911767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9dbe3a8085a316c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5788696409533522081 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-5788696409533522081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH5) = N3.frac (-5788696409533522081) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-5788696409533522081 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831084402717371755911767 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH5)) = N3.frac (831084402717371755911767) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831084402717371755911767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831084402717371755911767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH5)) = q11EdgeS000G009082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P02AtanDown ^ 2) 4 1 q11EdgeS000G009082P02AtanH5 q11EdgeS000G009082P02AtanH4 q11EdgeS000G009082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_35d5bdbd915b38f3 : q11EdgeS000G009082P02AtanH3 = N3.frac (565156410044473907367843521711285408396692073215) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P02AtanH3_exact : hsum (-q11EdgeS000G009082P02AtanDown ^ 2) 3 3 = q11EdgeS000G009082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G009082P02AtanDown = N3.frac (2405970991) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2405970991 : Int) * (2405970991 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5788696409533522081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P02AtanDown ^ 2) = (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) := pow_two q11EdgeS000G009082P02AtanDown
  have hBridge8 : (q11EdgeS000G009082P02AtanDown ^ 2) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P02AtanDown ^ 2)) = N3.frac (-5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P02AtanH3 = N3.frac (565156410044473907367843521711285408396692073215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_35d5bdbd915b38f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P02AtanH4 = N3.frac (831084402717371755911767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9dbe3a8085a316c9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5788696409533522081 : Int) * (831084402717371755911767 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-4810895298029361605388884387809372982227127 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH4) = N3.frac (-4810895298029361605388884387809372982227127) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-4810895298029361605388884387809372982227127 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565156410044473907367843521711285408396692073215 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH4)) = N3.frac (565156410044473907367843521711285408396692073215) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565156410044473907367843521711285408396692073215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565156410044473907367843521711285408396692073215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH4)) = q11EdgeS000G009082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P02AtanDown ^ 2) 3 2 q11EdgeS000G009082P02AtanH4 q11EdgeS000G009082P02AtanH3 q11EdgeS000G009082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_42a252742b9d1402 : q11EdgeS000G009082P02AtanH2 = N3.frac (298915531050958047537958604027584599286855928339510011802410066087504933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P02AtanH2_exact : hsum (-q11EdgeS000G009082P02AtanDown ^ 2) 2 4 = q11EdgeS000G009082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G009082P02AtanDown = N3.frac (2405970991) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2405970991 : Int) * (2405970991 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5788696409533522081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P02AtanDown ^ 2) = (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) := pow_two q11EdgeS000G009082P02AtanDown
  have hBridge8 : (q11EdgeS000G009082P02AtanDown ^ 2) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P02AtanDown ^ 2)) = N3.frac (-5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P02AtanH2 = N3.frac (298915531050958047537958604027584599286855928339510011802410066087504933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_42a252742b9d1402
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P02AtanH3 = N3.frac (565156410044473907367843521711285408396692073215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_35d5bdbd915b38f3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5788696409533522081 : Int) * (565156410044473907367843521711285408396692073215 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-3271518881649301061851851457813124486545803523971173613352871160415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH3) = N3.frac (-3271518881649301061851851457813124486545803523971173613352871160415) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-3271518881649301061851851457813124486545803523971173613352871160415 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298915531050958047537958604027584599286855928339510011802410066087504933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH3)) = N3.frac (298915531050958047537958604027584599286855928339510011802410066087504933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298915531050958047537958604027584599286855928339510011802410066087504933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298915531050958047537958604027584599286855928339510011802410066087504933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH3)) = q11EdgeS000G009082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P02AtanDown ^ 2) 2 3 q11EdgeS000G009082P02AtanH3 q11EdgeS000G009082P02AtanH2 q11EdgeS000G009082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_eefeff84859b3e3b : q11EdgeS000G009082P02AtanH1 = N3.frac (37642694511399954387358914162288417135723387736156407554326900463045843070761761091512231582907) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P02AtanH1_exact : hsum (-q11EdgeS000G009082P02AtanDown ^ 2) 1 5 = q11EdgeS000G009082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G009082P02AtanDown = N3.frac (2405970991) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2405970991 : Int) * (2405970991 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5788696409533522081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P02AtanDown ^ 2) = (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) := pow_two q11EdgeS000G009082P02AtanDown
  have hBridge8 : (q11EdgeS000G009082P02AtanDown ^ 2) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P02AtanDown ^ 2)) = N3.frac (-5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P02AtanH1 = N3.frac (37642694511399954387358914162288417135723387736156407554326900463045843070761761091512231582907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_eefeff84859b3e3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P02AtanH2 = N3.frac (298915531050958047537958604027584599286855928339510011802410066087504933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_42a252742b9d1402
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5788696409533522081 : Int) * (298915531050958047537958604027584599286855928339510011802410066087504933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-1730331261348486881962159516891280507748178790094357428975041023123348864701238756951925573 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH2) = N3.frac (-1730331261348486881962159516891280507748178790094357428975041023123348864701238756951925573) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-1730331261348486881962159516891280507748178790094357428975041023123348864701238756951925573 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37642694511399954387358914162288417135723387736156407554326900463045843070761761091512231582907 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH2)) = N3.frac (37642694511399954387358914162288417135723387736156407554326900463045843070761761091512231582907) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37642694511399954387358914162288417135723387736156407554326900463045843070761761091512231582907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37642694511399954387358914162288417135723387736156407554326900463045843070761761091512231582907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH2)) = q11EdgeS000G009082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P02AtanDown ^ 2) 1 4 q11EdgeS000G009082P02AtanH2 q11EdgeS000G009082P02AtanH1 q11EdgeS000G009082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4b710035b8b4c009 : q11EdgeS000G009082P02AtanH0 = N3.frac (8532779064776116096274944583964057937651107415231935243590414853710341718622389252813283570803138224888273344684150373) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P02AtanH0_exact : hsum (-q11EdgeS000G009082P02AtanDown ^ 2) 0 6 = q11EdgeS000G009082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G009082P02AtanDown = N3.frac (2405970991) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2405970991 : Int) * (2405970991 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5788696409533522081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P02AtanDown ^ 2) = (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) := pow_two q11EdgeS000G009082P02AtanDown
  have hBridge8 : (q11EdgeS000G009082P02AtanDown ^ 2) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P02AtanDown ^ 2)) = N3.frac (-5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P02AtanH0 = N3.frac (8532779064776116096274944583964057937651107415231935243590414853710341718622389252813283570803138224888273344684150373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4b710035b8b4c009
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P02AtanH1 = N3.frac (37642694511399954387358914162288417135723387736156407554326900463045843070761761091512231582907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_eefeff84859b3e3b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5788696409533522081 : Int) * (37642694511399954387358914162288417135723387736156407554326900463045843070761761091512231582907 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-217902130563308134235037723293427011473620528238050437137436646622402517475420221118465020376318573912029466669467 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH1) = N3.frac (-217902130563308134235037723293427011473620528238050437137436646622402517475420221118465020376318573912029466669467) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-217902130563308134235037723293427011473620528238050437137436646622402517475420221118465020376318573912029466669467 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532779064776116096274944583964057937651107415231935243590414853710341718622389252813283570803138224888273344684150373 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH1)) = N3.frac (8532779064776116096274944583964057937651107415231935243590414853710341718622389252813283570803138224888273344684150373) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532779064776116096274944583964057937651107415231935243590414853710341718622389252813283570803138224888273344684150373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532779064776116096274944583964057937651107415231935243590414853710341718622389252813283570803138224888273344684150373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P02AtanDown ^ 2)) * q11EdgeS000G009082P02AtanH1)) = q11EdgeS000G009082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P02AtanDown ^ 2) 0 5 q11EdgeS000G009082P02AtanH1 q11EdgeS000G009082P02AtanH0 q11EdgeS000G009082P02AtanH1_exact hBridge33
theorem q11EdgeS000G009082P02AtanP0_exact : (q11EdgeS000G009082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G009082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3bba2dea9737344f : q11EdgeS000G009082P02AtanP1 = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P02AtanP1_exact : (q11EdgeS000G009082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G009082P02AtanP1 = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3bba2dea9737344f
  have hBridge2 : q11EdgeS000G009082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P02AtanDown = N3.frac (2405970991) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2405970991 : Int) * (2405970991 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5788696409533522081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P02AtanDown ^ 2) = (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) := pow_two q11EdgeS000G009082P02AtanDown
  have hBridge10 : (q11EdgeS000G009082P02AtanDown ^ 2) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5788696409533522081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5788696409533522081 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P02AtanP0 * (q11EdgeS000G009082P02AtanDown ^ 2)) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5788696409533522081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (5788696409533522081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P02AtanP0 * (q11EdgeS000G009082P02AtanDown ^ 2)) = q11EdgeS000G009082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P02AtanDown ^ 2) 0 q11EdgeS000G009082P02AtanP0 q11EdgeS000G009082P02AtanP1 q11EdgeS000G009082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a0232f6b8b1eced3 : q11EdgeS000G009082P02AtanP2 = N3.frac (33509006121746289990098460068914570561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P02AtanP2_exact : (q11EdgeS000G009082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G009082P02AtanP2 = N3.frac (33509006121746289990098460068914570561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a0232f6b8b1eced3
  have hBridge2 : q11EdgeS000G009082P02AtanP1 = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3bba2dea9737344f
  have hBridge3 : q11EdgeS000G009082P02AtanDown = N3.frac (2405970991) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2405970991 : Int) * (2405970991 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5788696409533522081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P02AtanDown ^ 2) = (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) := pow_two q11EdgeS000G009082P02AtanDown
  have hBridge10 : (q11EdgeS000G009082P02AtanDown ^ 2) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5788696409533522081 : Int) * (5788696409533522081 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (33509006121746289990098460068914570561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P02AtanP1 * (q11EdgeS000G009082P02AtanDown ^ 2)) = N3.frac (33509006121746289990098460068914570561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33509006121746289990098460068914570561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (33509006121746289990098460068914570561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P02AtanP1 * (q11EdgeS000G009082P02AtanDown ^ 2)) = q11EdgeS000G009082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P02AtanDown ^ 2) 1 q11EdgeS000G009082P02AtanP1 q11EdgeS000G009082P02AtanP2 q11EdgeS000G009082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fd79971a3948cb2b : q11EdgeS000G009082P02AtanP3 = N3.frac (193973463423989560353071421346902466945100520545926057441) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P02AtanP3_exact : (q11EdgeS000G009082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G009082P02AtanP3 = N3.frac (193973463423989560353071421346902466945100520545926057441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fd79971a3948cb2b
  have hBridge2 : q11EdgeS000G009082P02AtanP2 = N3.frac (33509006121746289990098460068914570561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a0232f6b8b1eced3
  have hBridge3 : q11EdgeS000G009082P02AtanDown = N3.frac (2405970991) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2405970991 : Int) * (2405970991 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5788696409533522081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P02AtanDown ^ 2) = (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) := pow_two q11EdgeS000G009082P02AtanDown
  have hBridge10 : (q11EdgeS000G009082P02AtanDown ^ 2) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33509006121746289990098460068914570561 : Int) * (5788696409533522081 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (193973463423989560353071421346902466945100520545926057441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P02AtanP2 * (q11EdgeS000G009082P02AtanDown ^ 2)) = N3.frac (193973463423989560353071421346902466945100520545926057441) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193973463423989560353071421346902466945100520545926057441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (193973463423989560353071421346902466945100520545926057441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P02AtanP2 * (q11EdgeS000G009082P02AtanDown ^ 2)) = q11EdgeS000G009082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P02AtanDown ^ 2) 2 q11EdgeS000G009082P02AtanP2 q11EdgeS000G009082P02AtanP3 q11EdgeS000G009082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9d25bcd128541163 : q11EdgeS000G009082P02AtanP4 = N3.frac (1122853491267230338334057604433186013136971810496816630764090155607047854721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P02AtanP4_exact : (q11EdgeS000G009082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G009082P02AtanP4 = N3.frac (1122853491267230338334057604433186013136971810496816630764090155607047854721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9d25bcd128541163
  have hBridge2 : q11EdgeS000G009082P02AtanP3 = N3.frac (193973463423989560353071421346902466945100520545926057441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fd79971a3948cb2b
  have hBridge3 : q11EdgeS000G009082P02AtanDown = N3.frac (2405970991) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2405970991 : Int) * (2405970991 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5788696409533522081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P02AtanDown ^ 2) = (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) := pow_two q11EdgeS000G009082P02AtanDown
  have hBridge10 : (q11EdgeS000G009082P02AtanDown ^ 2) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193973463423989560353071421346902466945100520545926057441 : Int) * (5788696409533522081 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1122853491267230338334057604433186013136971810496816630764090155607047854721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P02AtanP3 * (q11EdgeS000G009082P02AtanDown ^ 2)) = N3.frac (1122853491267230338334057604433186013136971810496816630764090155607047854721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1122853491267230338334057604433186013136971810496816630764090155607047854721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1122853491267230338334057604433186013136971810496816630764090155607047854721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P02AtanP3 * (q11EdgeS000G009082P02AtanDown ^ 2)) = q11EdgeS000G009082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P02AtanDown ^ 2) 3 q11EdgeS000G009082P02AtanP3 q11EdgeS000G009082P02AtanP4 q11EdgeS000G009082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0d8ba6258c5ecd5a : q11EdgeS000G009082P02AtanP5 = N3.frac (6499857973330796250209222354395846840966083771746081474810166862635435131605692386606333594401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P02AtanP5_exact : (q11EdgeS000G009082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G009082P02AtanP5 = N3.frac (6499857973330796250209222354395846840966083771746081474810166862635435131605692386606333594401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0d8ba6258c5ecd5a
  have hBridge2 : q11EdgeS000G009082P02AtanP4 = N3.frac (1122853491267230338334057604433186013136971810496816630764090155607047854721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9d25bcd128541163
  have hBridge3 : q11EdgeS000G009082P02AtanDown = N3.frac (2405970991) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2405970991 : Int) * (2405970991 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5788696409533522081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P02AtanDown ^ 2) = (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) := pow_two q11EdgeS000G009082P02AtanDown
  have hBridge10 : (q11EdgeS000G009082P02AtanDown ^ 2) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1122853491267230338334057604433186013136971810496816630764090155607047854721 : Int) * (5788696409533522081 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (6499857973330796250209222354395846840966083771746081474810166862635435131605692386606333594401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P02AtanP4 * (q11EdgeS000G009082P02AtanDown ^ 2)) = N3.frac (6499857973330796250209222354395846840966083771746081474810166862635435131605692386606333594401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6499857973330796250209222354395846840966083771746081474810166862635435131605692386606333594401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (6499857973330796250209222354395846840966083771746081474810166862635435131605692386606333594401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P02AtanP4 * (q11EdgeS000G009082P02AtanDown ^ 2)) = q11EdgeS000G009082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P02AtanDown ^ 2) 4 q11EdgeS000G009082P02AtanP4 q11EdgeS000G009082P02AtanP5 q11EdgeS000G009082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ad3c0b373614adc8 : q11EdgeS000G009082P02AtanP6 = N3.frac (37625704512697815774832679858372384968723354924649218557377335266464808926988812418061500848113198833074031468481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P02AtanP6_exact : (q11EdgeS000G009082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G009082P02AtanP6 = N3.frac (37625704512697815774832679858372384968723354924649218557377335266464808926988812418061500848113198833074031468481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ad3c0b373614adc8
  have hBridge2 : q11EdgeS000G009082P02AtanP5 = N3.frac (6499857973330796250209222354395846840966083771746081474810166862635435131605692386606333594401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0d8ba6258c5ecd5a
  have hBridge3 : q11EdgeS000G009082P02AtanDown = N3.frac (2405970991) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2405970991 : Int) * (2405970991 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5788696409533522081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P02AtanDown ^ 2) = (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanDown) := pow_two q11EdgeS000G009082P02AtanDown
  have hBridge10 : (q11EdgeS000G009082P02AtanDown ^ 2) = N3.frac (5788696409533522081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6499857973330796250209222354395846840966083771746081474810166862635435131605692386606333594401 : Int) * (5788696409533522081 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (37625704512697815774832679858372384968723354924649218557377335266464808926988812418061500848113198833074031468481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P02AtanP5 * (q11EdgeS000G009082P02AtanDown ^ 2)) = N3.frac (37625704512697815774832679858372384968723354924649218557377335266464808926988812418061500848113198833074031468481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37625704512697815774832679858372384968723354924649218557377335266464808926988812418061500848113198833074031468481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (37625704512697815774832679858372384968723354924649218557377335266464808926988812418061500848113198833074031468481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P02AtanP5 * (q11EdgeS000G009082P02AtanDown ^ 2)) = q11EdgeS000G009082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P02AtanDown ^ 2) 5 q11EdgeS000G009082P02AtanP5 q11EdgeS000G009082P02AtanP6 q11EdgeS000G009082P02AtanP5_exact hBridge19
def q11EdgeS000G009082P02AtanSeries : QI := ⟨((20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809 : Rat) / (45045 * 2 ^ 494)), ((20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G009082P02AtanShifted : QI := ⟨((20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809 : Rat) / (45045 * 2 ^ 494)), ((20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G009082P02AtanPositive : QI := ⟨((68641648558930445011764950638940624071959293051443316860871295317692598502103163051671128619260345527212088512920356177412205381648160067633348887230004616211309789813 : Rat) / (859165191650390625 * 2 ^ 494)), ((68641648558970411382023603167507274911175296383006703771055290564901215018945232085354631544352874550364957467812579384777934881783632995979284527197369546617652510091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G009082P02AtanValue : QI := ⟨((1717485187973 : Rat) / 1099511627776), ((1717485187975 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_34bf4d99888c5abb : q11EdgeS000G009082P02AtanSeries.lo = N3.frac (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4865e1bc812799b0 : q11EdgeS000G009082P02AtanSeries.hi = N3.frac (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P02AtanSeries_exact : atser q11EdgeS000G009082P02AtanRatio = q11EdgeS000G009082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082P02AtanRatio q11EdgeS000G009082P02AtanDown q11EdgeS000G009082P02AtanUp q11EdgeS000G009082P02AtanH0 q11EdgeS000G009082P02AtanP6 q11EdgeS000G009082P02AtanSeries
    q11EdgeS000G009082P02AtanDown_exact q11EdgeS000G009082P02AtanUp_exact q11EdgeS000G009082P02AtanH0_exact q11EdgeS000G009082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P02AtanDown = N3.frac (2405970991) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G009082P02AtanUp = N3.frac (9623883965) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082P02AtanH0 = N3.frac (8532779064776116096274944583964057937651107415231935243590414853710341718622389252813283570803138224888273344684150373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4b710035b8b4c009
  have hBridge7 : q11EdgeS000G009082P02AtanP6 = N3.frac (37625704512697815774832679858372384968723354924649218557377335266464808926988812418061500848113198833074031468481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ad3c0b373614adc8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (2405970991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2405970991 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2405970991 : Int) * (8532779064776116096274944583964057937651107415231935243590414853710341718622389252813283570803138224888273344684150373 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (20529618902463445237285679829150087184631851120073027732869056823682590891702553025378925410809245140844419883388609854919829643 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanH0) = N3.frac (20529618902463445237285679829150087184631851120073027732869056823682590891702553025378925410809245140844419883388609854919829643) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2405970991 : Int) * (37625704512697815774832679858372384968723354924649218557377335266464808926988812418061500848113198833074031468481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (90526353573488735903309615618033946710232834252903010699868737691995585400692919659396535494482253476591171068586416834671 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanP6) = N3.frac (90526353573488735903309615618033946710232834252903010699868737691995585400692919659396535494482253476591171068586416834671) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (90526353573488735903309615618033946710232834252903010699868737691995585400692919659396535494482253476591171068586416834671 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (90526353573488735903309615618033946710232834252903010699868737691995585400692919659396535494482253476591171068586416834671 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanP6) / (13 : Rat)) = N3.frac (90526353573488735903309615618033946710232834252903010699868737691995585400692919659396535494482253476591171068586416834671) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((20529618902463445237285679829150087184631851120073027732869056823682590891702553025378925410809245140844419883388609854919829643 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (90526353573488735903309615618033946710232834252903010699868737691995585400692919659396535494482253476591171068586416834671 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanH0) - ((q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanP6) / (13 : Rat))) = N3.frac (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((20529618902463445237285679829150087184631851120073027732869056823682590891702553025378925410809245140844419883388609854919829643 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (90526353573488735903309615618033946710232834252903010699868737691995585400692919659396535494482253476591171068586416834671 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (20165263915904741053956784852451482932000323129354728028818765100730419528879436825723058569431985436414413128081964989001008763187057121081541613364839 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanH0) + ((q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanP6) / (13 : Rat))) = N3.frac (20165263915904741053956784852451482932000323129354728028818765100730419528879436825723058569431985436414413128081964989001008763187057121081541613364839) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9623883965 : Int) * 274877906944 - (2405970991 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G009082P02AtanUp - q11EdgeS000G009082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((20165263915904741053956784852451482932000323129354728028818765100730419528879436825723058569431985436414413128081964989001008763187057121081541613364839 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanH0) + ((q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P02AtanUp - q11EdgeS000G009082P02AtanDown)) = N3.frac (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082P02AtanSeries.lo = N3.frac (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34bf4d99888c5abb
  have hBridge52 : q11EdgeS000G009082P02AtanSeries.hi = N3.frac (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4865e1bc812799b0
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanH0) - ((q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanP6) / (13 : Rat))) = q11EdgeS000G009082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanH0) + ((q11EdgeS000G009082P02AtanDown * q11EdgeS000G009082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P02AtanUp - q11EdgeS000G009082P02AtanDown)) = q11EdgeS000G009082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c56c94f162227c6c : q11EdgeS000G009082P02AtanShifted.lo = N3.frac (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4fc56b0ecce3d04a : q11EdgeS000G009082P02AtanShifted.hi = N3.frac (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P02AtanShifted_exact : atanS q11EdgeS000G009082P02AtanReduced = q11EdgeS000G009082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082P02AtanReduced q11EdgeS000G009082P02AtanRatio q11EdgeS000G009082P02AtanIndex q11EdgeS000G009082P02AtanSeries q11EdgeS000G009082P02AtanShifted
    q11EdgeS000G009082P02AtanIndex_exact q11EdgeS000G009082P02AtanRatio_exact q11EdgeS000G009082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P02AtanSeries.lo = N3.frac (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34bf4d99888c5abb
  have hBridge5 : q11EdgeS000G009082P02AtanSeries.hi = N3.frac (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4865e1bc812799b0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082P02AtanSeries.lo) = N3.frac (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082P02AtanSeries.hi) = N3.frac (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082P02AtanShifted.lo = N3.frac (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c56c94f162227c6c
  have hBridge17 : q11EdgeS000G009082P02AtanShifted.hi = N3.frac (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4fc56b0ecce3d04a
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082P02AtanSeries.lo) = q11EdgeS000G009082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082P02AtanSeries.hi) = q11EdgeS000G009082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ff1af51e1ee26259 : q11EdgeS000G009082P02AtanPositive.lo = N3.frac (68641648558930445011764950638940624071959293051443316860871295317692598502103163051671128619260345527212088512920356177412205381648160067633348887230004616211309789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_979d4b60535ab8fb : q11EdgeS000G009082P02AtanPositive.hi = N3.frac (68641648558970411382023603167507274911175296383006703771055290564901215018945232085354631544352874550364957467812579384777934881783632995979284527197369546617652510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P02AtanPositive_exact : atanP q11EdgeS000G009082P02AtanMagnitude = q11EdgeS000G009082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082P02AtanMagnitude q11EdgeS000G009082P02AtanReduced q11EdgeS000G009082P02AtanShifted q11EdgeS000G009082P02AtanPositive
    q11EdgeS000G009082P02AtanReduced_exact q11EdgeS000G009082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P02AtanMagnitude = N3.frac (2382956848147320320389) (20857715025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt7 : (1 : Int) * 20857715025000000000 < (2382956848147320320389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2362099133122320320388 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082P02AtanShifted.lo = N3.frac (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c56c94f162227c6c
  have hBridge24 : q11EdgeS000G009082P02AtanShifted.hi = N3.frac (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4fc56b0ecce3d04a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (20165263918000129875454104045078317551284493641352153634717020590354721994293318216639411174630595092696107835965776047289281402228085353424642232854119 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68641648558930445011764950638940624071959293051443316860871295317692598502103163051671128619260345527212088512920356177412205381648160067633348887230004616211309789813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P02AtanShifted.hi) = N3.frac (68641648558930445011764950638940624071959293051443316860871295317692598502103163051671128619260345527212088512920356177412205381648160067633348887230004616211309789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (20165263915904741053956784225103852667723383319419091795843514398816878156261572675632706363902578609612479888463974012238992170410241615777672949094809 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68641648558970411382023603167507274911175296383006703771055290564901215018945232085354631544352874550364957467812579384777934881783632995979284527197369546617652510091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P02AtanShifted.lo) = N3.frac (68641648558970411382023603167507274911175296383006703771055290564901215018945232085354631544352874550364957467812579384777934881783632995979284527197369546617652510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082P02AtanPositive.lo = N3.frac (68641648558930445011764950638940624071959293051443316860871295317692598502103163051671128619260345527212088512920356177412205381648160067633348887230004616211309789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ff1af51e1ee26259
  have hBridge46 : q11EdgeS000G009082P02AtanPositive.hi = N3.frac (68641648558970411382023603167507274911175296383006703771055290564901215018945232085354631544352874550364957467812579384777934881783632995979284527197369546617652510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_979d4b60535ab8fb
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68641648558930445011764950638940624071959293051443316860871295317692598502103163051671128619260345527212088512920356177412205381648160067633348887230004616211309789813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68641648558930445011764950638940624071959293051443316860871295317692598502103163051671128619260345527212088512920356177412205381648160067633348887230004616211309789813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P02AtanShifted.hi) = q11EdgeS000G009082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68641648558970411382023603167507274911175296383006703771055290564901215018945232085354631544352874550364957467812579384777934881783632995979284527197369546617652510091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68641648558970411382023603167507274911175296383006703771055290564901215018945232085354631544352874550364957467812579384777934881783632995979284527197369546617652510091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P02AtanShifted.lo) = q11EdgeS000G009082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082P02AtanValue_exact : atanI q11EdgeS000G009082P02AtanArgument = q11EdgeS000G009082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082P02AtanArgument q11EdgeS000G009082P02AtanMagnitude q11EdgeS000G009082P02AtanPositive q11EdgeS000G009082P02AtanValue
    q11EdgeS000G009082P02AtanMagnitude_exact q11EdgeS000G009082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P02AtanArgument = N3.frac (2382956848147320320389) (20857715025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt7 : (0 : Int) * 20857715025000000000 ≤ (2382956848147320320389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382956848147320320389 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P02AtanPositive.lo = N3.frac (68641648558930445011764950638940624071959293051443316860871295317692598502103163051671128619260345527212088512920356177412205381648160067633348887230004616211309789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ff1af51e1ee26259
  have hBridge10 : q11EdgeS000G009082P02AtanPositive.hi = N3.frac (68641648558970411382023603167507274911175296383006703771055290564901215018945232085354631544352874550364957467812579384777934881783632995979284527197369546617652510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_979d4b60535ab8fb
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1717485187973 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68641648558930445011764950638940624071959293051443316860871295317692598502103163051671128619260345527212088512920356177412205381648160067633348887230004616211309789813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12715421986562345557194626147962639556545062897182509459031644974722919052039278008885795215545954223496141093331406492584511762313019766866465729691384978296052645888 rfl
  have hInt13 : (68641648558930445011764950638940624071959293051443316860871295317692598502103163051671128619260345527212088512920356177412205381648160067633348887230004616211309789813 : Int) * 1099511627776 < ((1717485187973 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31228066591245113837362888607047728019219188145424873506734206664753602815190828978088951163358731976783360191782268922517192632834961736765359575908615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G009082P02AtanPositive.lo) = N3.frac (1717485187973) 1099511627776 := root129_rdn_cert (1717485187973 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1717485187975 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68641648558970411382023603167507274911175296383006703771055290564901215018945232085354631544352874550364957467812579384777934881783632995979284527197369546617652510091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12715422228144241995333715727976550737079392394670852414659260021229039525920845388055030499975404301180897182434566729139459332386144997484338572586226466087675887615 rfl
  have hInt17 : (68641648558970411382023603167507274911175296383006703771055290564901215018945232085354631544352874550364957467812579384777934881783632995979284527197369546617652510091 : Int) * 1099511627776 ≤ (1717485187975 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31228066349663217399223799027033816838684858647936530551106591618247482341309261598919715878929281899098604102679108685962245062761836506147486733013773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G009082P02AtanPositive.hi) = N3.frac (1717485187975) 1099511627776 := root129_rup_cert (1717485187975 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082P02AtanValue.lo = N3.frac (1717485187973) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G009082P02AtanValue.hi = N3.frac (1717485187975) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717485187973 : Int) * 1099511627776 = (1717485187973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082P02AtanPositive.lo) = q11EdgeS000G009082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717485187975 : Int) * 1099511627776 = (1717485187975 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082P02AtanPositive.hi) = q11EdgeS000G009082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082P02 : EV := ⟨⟨((-178755959201 : Rat) / 274877906944), ((-715023836801 : Rat) / 1099511627776)⟩, ⟨((709387036407 : Rat) / 1099511627776), ((88673379551 : Rat) / 137438953472)⟩, ⟨((1717485187973 : Rat) / 1099511627776), ((1717485187975 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G009082P02AtU_exact : edge q11EdgeS000G009082P02U q11EdgeS000G009082Y = q11EdgeS000G009082P02 := by
  refine q11Edge082_exact q11EdgeS000G009082P02U q11EdgeS000G009082Y q11EdgeS000G009082P02LogArgument q11EdgeS000G009082P02AtanArgument q11EdgeS000G009082P02LogValue q11EdgeS000G009082P02AtanValue q11EdgeS000G009082P02
    q11EdgeS000G009082P02LogArgument_exact q11EdgeS000G009082P02AtanArgument_exact q11EdgeS000G009082P02LogValue_exact q11EdgeS000G009082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P02U = N3.frac (2382956848147320320389) (1250066367045031805000) := rfl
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
  have hInt18 : (0 : Int) * 1250066367045031805000 ≤ (2382956848147320320389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382956848147320320389 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082P02LogValue.lo = N3.frac (709387036407) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G009082P02LogValue.hi = N3.frac (88673379551) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (709387036407 : Int) * (1099511627776 : Int) = (709387036407 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P02LogValue.lo) = N3.frac (709387036407) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (88673379551 : Int) * (137438953472 : Int) = (88673379551 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P02LogValue.hi) = N3.frac (88673379551) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082P02AtanValue.lo = N3.frac (1717485187973) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G009082P02AtanValue.hi = N3.frac (1717485187975) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((709387036407 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390124591369 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P02LogValue.lo) - (1 : Rat)) = N3.frac (-390124591369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2382956848147320320389 : Int) * (-390124591369 : Int) * (1374462506057713603009241415680000 : Int) = (-929650066633433524704108784122541 : Int) * 1250066367045031805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P02LogValue.lo) - (1 : Rat))) = N3.frac (-929650066633433524704108784122541) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (1717485187973 : Int) * (4295195331430355009403879424 : Int) = (111946301907498098107265625 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082P02AtanValue.lo) = N3.frac (111946301907498098107265625) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-929650066633433524704108784122541 : Int) * 4295195331430355009403879424 + (111946301907498098107265625 : Int) * 1374462506057713603009241415680000) * (1374462506057713603009241415680000 : Int) = (-893827250023034133309783784122541 : Int) * 1374462506057713603009241415680000 * 4295195331430355009403879424 := rfl
  have hBridge57 : ((q11EdgeS000G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P02AtanValue.lo)) = N3.frac (-893827250023034133309783784122541) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((88673379551 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-48765573921 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P02LogValue.hi) - (1 : Rat)) = N3.frac (-48765573921) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171807813257214200376155176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2382956848147320320389 : Int) * (-48765573921 : Int) * (171807813257214200376155176960000 : Int) = (-116206258328881320981995182975269 : Int) * 1250066367045031805000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P02LogValue.hi) - (1 : Rat))) = N3.frac (-116206258328881320981995182975269) (171807813257214200376155176960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (1717485187975 : Int) * (4295195331430355009403879424 : Int) = (111946301907628458826171875 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082P02AtanValue.hi) = N3.frac (111946301907628458826171875) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171807813257214200376155176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171807813257214200376155176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-116206258328881320981995182975269 : Int) * 4295195331430355009403879424 + (111946301907628458826171875 : Int) * 171807813257214200376155176960000) * (171807813257214200376155176960000 : Int) = (-111728406252576182628948307975269 : Int) * 171807813257214200376155176960000 * 4295195331430355009403879424 := rfl
  have hBridge77 : ((q11EdgeS000G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P02AtanValue.hi)) = N3.frac (-111728406252576182628948307975269) (171807813257214200376155176960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374462506057713603009241415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-715023836804 : Int) * 1374462506057713603009241415680000 ≤ (-893827250023034133309783784122541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1255479273600926361830207923421184 rfl
  have hInt80 : (-893827250023034133309783784122541 : Int) * 1099511627776 < ((-715023836804 : Int)+1) * 1374462506057713603009241415680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118983232456787241179033492258815 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P02AtanValue.lo))) = N3.frac (-715023836804) 1099511627776 := root129_rdn_cert (-715023836804 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171807813257214200376155176960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-715023836801 : Int)-1) * 171807813257214200376155176960000 < (-111728406252576182628948307975269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146563703113697142025489540448255 rfl
  have hInt84 : (-111728406252576182628948307975269 : Int) * 1099511627776 ≤ (-715023836801 : Int) * 171807813257214200376155176960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25244110143517058350665636511744 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P02AtanValue.hi))) = N3.frac (-715023836801) 1099511627776 := root129_rup_cert (-715023836801 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082P02.g.lo = N3.frac (-178755959201) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-715023836804 : Int) * 274877906944 = (-178755959201 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P02AtanValue.lo))) = q11EdgeS000G009082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082P02.g.hi = N3.frac (-715023836801) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-715023836801 : Int) * 1099511627776 = (-715023836801 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P02AtanValue.hi))) = q11EdgeS000G009082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082P02.l.lo = N3.frac (709387036407) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (709387036407 : Int) * 1099511627776 = (709387036407 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P02LogValue.lo) = q11EdgeS000G009082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082P02.l.hi = N3.frac (88673379551) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (88673379551 : Int) * 137438953472 = (88673379551 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P02LogValue.hi) = q11EdgeS000G009082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082P02.a.lo = N3.frac (1717485187973) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1717485187973 : Int) * 1099511627776 = (1717485187973 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G009082P02AtanValue.lo = q11EdgeS000G009082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082P02.a.hi = N3.frac (1717485187975) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1717485187975 : Int) * 1099511627776 = (1717485187975 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G009082P02AtanValue.hi = q11EdgeS000G009082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082P02_exact : edge (q11EdgeS000G009082X - pinnedEdge 2) q11EdgeS000G009082Y = q11EdgeS000G009082P02 := by
  rw [q11EdgeS000G009082P02U_exact]
  exact q11EdgeS000G009082P02AtU_exact

end Li2Lean.P0.Q11Data
end
