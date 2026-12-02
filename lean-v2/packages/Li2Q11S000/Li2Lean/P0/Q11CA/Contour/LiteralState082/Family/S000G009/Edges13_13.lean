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
def q11EdgeS000G009082F04U : Rat := ((8633288683372479345389 : Rat) / 1250066367045031805000)
def q11EdgeS000G009082F04LogArgument : Rat := ((74534108534723382034285569728115417955561321 : Rat) / 1562665922017164178753632733461558025000000)
def q11EdgeS000G009082F04AtanArgument : Rat := ((8633288683372479345389 : Rat) / 20857715025000000000)
theorem q11EdgeS000G009082F04U_exact : q11EdgeS000G009082X + frequencyEdge 4 = q11EdgeS000G009082F04U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007990031669836222889 : Int) * 2 + (9 : Int) * 1250066367045031805000) * (1250066367045031805000 : Int) = (8633288683372479345389 : Int) * 1250066367045031805000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G009082X + frequencyEdge 4) = N3.frac (8633288683372479345389) (1250066367045031805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082F04U = N3.frac (8633288683372479345389) (1250066367045031805000) := rfl
  have hInt9 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8633288683372479345389 : Int) * 1250066367045031805000 = (8633288683372479345389 : Int) * 1250066367045031805000 := rfl
  have hBridge12 : (q11EdgeS000G009082X + frequencyEdge 4) = q11EdgeS000G009082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G009082F04LogArgument_exact : q11EdgeS000G009082F04U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082F04LogArgument := by
  have hBridge1 : q11EdgeS000G009082F04U = N3.frac (8633288683372479345389) (1250066367045031805000) := rfl
  have hInt2 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8633288683372479345389 : Int) * (8633288683372479345389 : Int) * (1562665922017164178753632733461558025000000 : Int) = (74533673490447317923534944728115417955561321 : Int) * 1250066367045031805000 * 1250066367045031805000 := rfl
  have hBridge6 : (q11EdgeS000G009082F04U * q11EdgeS000G009082F04U) = N3.frac (74533673490447317923534944728115417955561321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F04U ^ 2) = (q11EdgeS000G009082F04U * q11EdgeS000G009082F04U) := pow_two q11EdgeS000G009082F04U
  have hBridge8 : (q11EdgeS000G009082F04U ^ 2) = N3.frac (74533673490447317923534944728115417955561321) (1562665922017164178753632733461558025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((74533673490447317923534944728115417955561321 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 1562665922017164178753632733461558025000000) * (1562665922017164178753632733461558025000000 : Int) = (74534108534723382034285569728115417955561321 : Int) * 1562665922017164178753632733461558025000000 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082F04U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (74534108534723382034285569728115417955561321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082F04LogArgument = N3.frac (74534108534723382034285569728115417955561321) (1562665922017164178753632733461558025000000) := rfl
  have hInt23 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74534108534723382034285569728115417955561321 : Int) * 1562665922017164178753632733461558025000000 = (74534108534723382034285569728115417955561321 : Int) * 1562665922017164178753632733461558025000000 := rfl
  have hBridge26 : ((q11EdgeS000G009082F04U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082F04AtanArgument_exact : q11EdgeS000G009082F04U / q11EdgeS000G009082Y = q11EdgeS000G009082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G009082F04U = N3.frac (8633288683372479345389) (1250066367045031805000) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8633288683372479345389 : Int) * 250013273409006361 * (20857715025000000000 : Int) = (8633288683372479345389 : Int) * 1250066367045031805000 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082F04U / q11EdgeS000G009082Y) = N3.frac (8633288683372479345389) (20857715025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082F04AtanArgument = N3.frac (8633288683372479345389) (20857715025000000000) := rfl
  have hInt10 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8633288683372479345389 : Int) * 20857715025000000000 = (8633288683372479345389 : Int) * 20857715025000000000 := rfl
  have hBridge13 : (q11EdgeS000G009082F04U / q11EdgeS000G009082Y) = q11EdgeS000G009082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082F04LogK : Int := 6
def q11EdgeS000G009082F04LogDown : Rat := ((409712087635 : Rat) / 549755813888)
def q11EdgeS000G009082F04LogUp : Rat := ((819424175271 : Rat) / 1099511627776)
def q11EdgeS000G009082F04LogY : Rat := ((-140043726253 : Rat) / 959467901523)
theorem q11EdgeS000G009082F04LogK_exact : logRed q11EdgeS000G009082F04LogArgument = q11EdgeS000G009082F04LogK := by
  have hBridge1 : q11EdgeS000G009082F04LogArgument = N3.frac (74534108534723382034285569728115417955561321) (1562665922017164178753632733461558025000000) := rfl
  have hInt2 : (1562665922017164178753632733461558025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (484389700518577599089908267027595171173081 : Int) * 74534108534723382034285569728115417955561321 + (-23103821490488265436725705287430180767589576 : Int) * 1562665922017164178753632733461558025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082F04LogArgument.num = (74534108534723382034285569728115417955561321 : Int) ∧ q11EdgeS000G009082F04LogArgument.den = (1562665922017164178753632733461558025000000 : Nat) := N3.canonical hInt2 (484389700518577599089908267027595171173081) (-23103821490488265436725705287430180767589576) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74534108534723382034285569728115417955561321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74534108534723382034285569728115417955561321 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74534108534723382034285569728115417955561321 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (74534108534723382034285569728115417955561321 : Int) * 1 * (50005309504549253720116247470769856800000000 : Int) = (74534108534723382034285569728115417955561321 : Int) * 1562665922017164178753632733461558025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G009082F04LogArgument / pow2z (5 : Int)) = N3.frac (74534108534723382034285569728115417955561321) (50005309504549253720116247470769856800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50005309504549253720116247470769856800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50005309504549253720116247470769856799999999 rfl
  have hInt41 : (4 : Int) * 50005309504549253720116247470769856800000000 < (74534108534723382034285569728115417955561321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23581087585973131222391719301266826666683962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G009082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G009082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74534108534723382034285569728115417955561321 : Int) - (Nat.log2 1562665922017164178753632733461558025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G009082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G009082F04LogDown_exact : rdn (q11EdgeS000G009082F04LogArgument / pow2z q11EdgeS000G009082F04LogK) = q11EdgeS000G009082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G009082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G009082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F04LogArgument = N3.frac (74534108534723382034285569728115417955561321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100010619009098507440232494941539713600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74534108534723382034285569728115417955561321 : Int) * 1 * (100010619009098507440232494941539713600000000 : Int) = (74534108534723382034285569728115417955561321 : Int) * 1562665922017164178753632733461558025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F04LogArgument / pow2z q11EdgeS000G009082F04LogK) = N3.frac (74534108534723382034285569728115417955561321) (100010619009098507440232494941539713600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100010619009098507440232494941539713600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819424175270 : Int) * 100010619009098507440232494941539713600000000 ≤ (74534108534723382034285569728115417955561321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74030913004770028462106268489803412494852096 rfl
  have hInt18 : (74534108534723382034285569728115417955561321 : Int) * 1099511627776 < ((819424175270 : Int)+1) * 100010619009098507440232494941539713600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25979706004328478978126226451736301105147903 rfl
  have hBridge19 : (rdn (q11EdgeS000G009082F04LogArgument / pow2z q11EdgeS000G009082F04LogK)) = N3.frac (819424175270) 1099511627776 := root129_rdn_cert (819424175270 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082F04LogDown = N3.frac (409712087635) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819424175270 : Int) * 549755813888 = (409712087635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G009082F04LogArgument / pow2z q11EdgeS000G009082F04LogK)) = q11EdgeS000G009082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082F04LogUp_exact : rup (q11EdgeS000G009082F04LogArgument / pow2z q11EdgeS000G009082F04LogK) = q11EdgeS000G009082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G009082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G009082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F04LogArgument = N3.frac (74534108534723382034285569728115417955561321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100010619009098507440232494941539713600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74534108534723382034285569728115417955561321 : Int) * 1 * (100010619009098507440232494941539713600000000 : Int) = (74534108534723382034285569728115417955561321 : Int) * 1562665922017164178753632733461558025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F04LogArgument / pow2z q11EdgeS000G009082F04LogK) = N3.frac (74534108534723382034285569728115417955561321) (100010619009098507440232494941539713600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100010619009098507440232494941539713600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819424175271 : Int)-1) * 100010619009098507440232494941539713600000000 < (74534108534723382034285569728115417955561321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74030913004770028462106268489803412494852095 rfl
  have hInt18 : (74534108534723382034285569728115417955561321 : Int) * 1099511627776 ≤ (819424175271 : Int) * 100010619009098507440232494941539713600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25979706004328478978126226451736301105147904 rfl
  have hBridge19 : (rup (q11EdgeS000G009082F04LogArgument / pow2z q11EdgeS000G009082F04LogK)) = N3.frac (819424175271) 1099511627776 := root129_rup_cert (819424175271 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082F04LogUp = N3.frac (819424175271) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819424175271 : Int) * 1099511627776 = (819424175271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G009082F04LogArgument / pow2z q11EdgeS000G009082F04LogK)) = q11EdgeS000G009082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082F04LogY_exact : logCoordinate q11EdgeS000G009082F04LogDown = q11EdgeS000G009082F04LogY := by
  have hBridge1 : q11EdgeS000G009082F04LogDown = N3.frac (409712087635) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409712087635 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140043726253 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082F04LogDown - (1 : Rat)) = N3.frac (-140043726253) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409712087635 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959467901523 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082F04LogDown + (1 : Rat)) = N3.frac (959467901523) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140043726253 : Int) * 549755813888 * (959467901523 : Int) = (-140043726253 : Int) * 549755813888 * (959467901523 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082F04LogDown - (1 : Rat)) / (q11EdgeS000G009082F04LogDown + (1 : Rat))) = N3.frac (-140043726253) (959467901523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082F04LogDown = ((q11EdgeS000G009082F04LogDown - (1 : Rat)) / (q11EdgeS000G009082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082F04LogDown = N3.frac (-140043726253) (959467901523) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082F04LogY = N3.frac (-140043726253) (959467901523) := rfl
  have hInt23 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140043726253 : Int) * 959467901523 = (-140043726253 : Int) * 959467901523 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082F04LogDown = q11EdgeS000G009082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082F04LogH0 : Rat := ((85458828254704304600045664557884242151468162110441695689710829250866089613047541615734945951948735149598658096614814508836 : Rat) / 84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955)
def q11EdgeS000G009082F04LogH1 : Rat := ((31121666394249145985780799827977571269715517984225257977645685413556660797456504788315526421513209 : Rat) / 92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395)
def q11EdgeS000G009082F04LogH2 : Rat := ((20333911352665648541448379974069283341642401829968639343289491985413872416 : Rat) / 100120307816352074390013441258071708772645016948611667437380676358541020755)
def q11EdgeS000G009082F04LogH3 : Rat := ((3159758459502345556658966006875706136988865221517 : Rat) / 21751603162980448960490903927420560537926147533919)
def q11EdgeS000G009082F04LogH4 : Rat := ((381587977849921047988700 : Rat) / 3375455064860813827638273)
def q11EdgeS000G009082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082F04LogP1 : Rat := ((19612245262825201420009 : Rat) / 920578654052949225719529)
def q11EdgeS000G009082F04LogP2 : Rat := ((384640164249209553924215321878300870025560081 : Rat) / 847465058297939569889255997172229631347771981841)
def q11EdgeS000G009082F04LogP3 : Rat := ((7543657239188867470926268172829583120754317400517818544966745060729 : Rat) / 780158242724821358883221620192766561864766365833337668343226049547072889)
def q11EdgeS000G009082F04LogP4 : Rat := ((147948055953658903445659451724271253712207149127159703543224581220057784759794257740726561 : Rat) / 718197025035930113842154761746617699886011260295660644419840633853558142284173612695616833749281)
def q11EdgeS000G009082F04LogP5 : Rat := ((2901593559521344666526780370367440628550335594125677383410224717507804861655076777167188420868135680288583159049 : Rat) / 661156850652408822228599282937573637060915026576851889635999799701722931739523208440051815629927104061016758028011408649)
def q11EdgeS000G009082F04LogP6 : Rat := ((56906764542366606049564800796016460398006700136180007734733742773896867321872576456621664039514639075815359745666360729595917898011441 : Rat) / 608646883691481278746136527305280877147843732090088690067367084207509082773966914107420995230876052817718310791781446178255437712259867878806321)
theorem q11EdgeS000G009082F04LogH6_exact : hsum (q11EdgeS000G009082F04LogY ^ 2) 6 0 = q11EdgeS000G009082F04LogH6 := by
  have hBridge1 : q11EdgeS000G009082F04LogY = N3.frac (-140043726253) (959467901523) := rfl
  have hInt2 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140043726253 : Int) * (-140043726253 : Int) * (920578654052949225719529 : Int) = (19612245262825201420009 : Int) * 959467901523 * 959467901523 := rfl
  have hBridge6 : (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) = N3.frac (19612245262825201420009) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F04LogY ^ 2) = (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) := pow_two q11EdgeS000G009082F04LogY
  have hBridge8 : (q11EdgeS000G009082F04LogY ^ 2) = N3.frac (19612245262825201420009) (920578654052949225719529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082F04LogH5_exact : hsum (q11EdgeS000G009082F04LogY ^ 2) 5 1 = q11EdgeS000G009082F04LogH5 := by
  have hBridge1 : q11EdgeS000G009082F04LogY = N3.frac (-140043726253) (959467901523) := rfl
  have hInt2 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140043726253 : Int) * (-140043726253 : Int) * (920578654052949225719529 : Int) = (19612245262825201420009 : Int) * 959467901523 * 959467901523 := rfl
  have hBridge6 : (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) = N3.frac (19612245262825201420009) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F04LogY ^ 2) = (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) := pow_two q11EdgeS000G009082F04LogY
  have hBridge8 : (q11EdgeS000G009082F04LogY ^ 2) = N3.frac (19612245262825201420009) (920578654052949225719529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19612245262825201420009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 920578654052949225719529 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH6)) = q11EdgeS000G009082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F04LogY ^ 2) 5 0 q11EdgeS000G009082F04LogH6 q11EdgeS000G009082F04LogH5 q11EdgeS000G009082F04LogH6_exact hBridge32
theorem q11EdgeS000G009082F04LogH4_exact : hsum (q11EdgeS000G009082F04LogY ^ 2) 4 2 = q11EdgeS000G009082F04LogH4 := by
  have hBridge1 : q11EdgeS000G009082F04LogY = N3.frac (-140043726253) (959467901523) := rfl
  have hInt2 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140043726253 : Int) * (-140043726253 : Int) * (920578654052949225719529 : Int) = (19612245262825201420009 : Int) * 959467901523 * 959467901523 := rfl
  have hBridge6 : (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) = N3.frac (19612245262825201420009) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F04LogY ^ 2) = (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) := pow_two q11EdgeS000G009082F04LogY
  have hBridge8 : (q11EdgeS000G009082F04LogY ^ 2) = N3.frac (19612245262825201420009) (920578654052949225719529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F04LogH4 = N3.frac (381587977849921047988700) (3375455064860813827638273) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10126365194582441482914819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19612245262825201420009 : Int) * (1 : Int) * (10126365194582441482914819 : Int) = (19612245262825201420009 : Int) * 920578654052949225719529 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH5) = N3.frac (19612245262825201420009) (10126365194582441482914819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10126365194582441482914819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3375455064860813827638273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10126365194582441482914819 + (19612245262825201420009 : Int) * 9) * (3375455064860813827638273 : Int) = (381587977849921047988700 : Int) * 9 * 10126365194582441482914819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH5)) = N3.frac (381587977849921047988700) (3375455064860813827638273) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3375455064860813827638273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3375455064860813827638273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (381587977849921047988700 : Int) * 3375455064860813827638273 = (381587977849921047988700 : Int) * 3375455064860813827638273 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH5)) = q11EdgeS000G009082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F04LogY ^ 2) 4 1 q11EdgeS000G009082F04LogH5 q11EdgeS000G009082F04LogH4 q11EdgeS000G009082F04LogH5_exact hBridge32
theorem q11EdgeS000G009082F04LogH3_exact : hsum (q11EdgeS000G009082F04LogY ^ 2) 3 3 = q11EdgeS000G009082F04LogH3 := by
  have hBridge1 : q11EdgeS000G009082F04LogY = N3.frac (-140043726253) (959467901523) := rfl
  have hInt2 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140043726253 : Int) * (-140043726253 : Int) * (920578654052949225719529 : Int) = (19612245262825201420009 : Int) * 959467901523 * 959467901523 := rfl
  have hBridge6 : (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) = N3.frac (19612245262825201420009) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F04LogY ^ 2) = (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) := pow_two q11EdgeS000G009082F04LogY
  have hBridge8 : (q11EdgeS000G009082F04LogY ^ 2) = N3.frac (19612245262825201420009) (920578654052949225719529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F04LogH3 = N3.frac (3159758459502345556658966006875706136988865221517) (21751603162980448960490903927420560537926147533919) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F04LogH4 = N3.frac (381587977849921047988700) (3375455064860813827638273) := rfl
  have hInt19 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3375455064860813827638273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3107371880425778422927271989631508648275163933417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19612245262825201420009 : Int) * (381587977849921047988700 : Int) * (3107371880425778422927271989631508648275163933417 : Int) = (7483797010938161961670573892028212673385898300 : Int) * 920578654052949225719529 * 3375455064860813827638273 := rfl
  have hBridge23 : ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH4) = N3.frac (7483797010938161961670573892028212673385898300) (3107371880425778422927271989631508648275163933417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3107371880425778422927271989631508648275163933417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21751603162980448960490903927420560537926147533919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3107371880425778422927271989631508648275163933417 + (7483797010938161961670573892028212673385898300 : Int) * 7) * (21751603162980448960490903927420560537926147533919 : Int) = (3159758459502345556658966006875706136988865221517 : Int) * 7 * 3107371880425778422927271989631508648275163933417 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH4)) = N3.frac (3159758459502345556658966006875706136988865221517) (21751603162980448960490903927420560537926147533919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21751603162980448960490903927420560537926147533919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21751603162980448960490903927420560537926147533919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3159758459502345556658966006875706136988865221517 : Int) * 21751603162980448960490903927420560537926147533919 = (3159758459502345556658966006875706136988865221517 : Int) * 21751603162980448960490903927420560537926147533919 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH4)) = q11EdgeS000G009082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F04LogY ^ 2) 3 2 q11EdgeS000G009082F04LogH4 q11EdgeS000G009082F04LogH3 q11EdgeS000G009082F04LogH4_exact hBridge32
theorem q11EdgeS000G009082F04LogH2_exact : hsum (q11EdgeS000G009082F04LogY ^ 2) 2 4 = q11EdgeS000G009082F04LogH2 := by
  have hBridge1 : q11EdgeS000G009082F04LogY = N3.frac (-140043726253) (959467901523) := rfl
  have hInt2 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140043726253 : Int) * (-140043726253 : Int) * (920578654052949225719529 : Int) = (19612245262825201420009 : Int) * 959467901523 * 959467901523 := rfl
  have hBridge6 : (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) = N3.frac (19612245262825201420009) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F04LogY ^ 2) = (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) := pow_two q11EdgeS000G009082F04LogY
  have hBridge8 : (q11EdgeS000G009082F04LogY ^ 2) = N3.frac (19612245262825201420009) (920578654052949225719529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F04LogH2 = N3.frac (20333911352665648541448379974069283341642401829968639343289491985413872416) (100120307816352074390013441258071708772645016948611667437380676358541020755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F04LogH3 = N3.frac (3159758459502345556658966006875706136988865221517) (21751603162980448960490903927420560537926147533919) := rfl
  have hInt19 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21751603162980448960490903927420560537926147533919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20024061563270414878002688251614341754529003389722333487476135271708204151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19612245262825201420009 : Int) * (3159758459502345556658966006875706136988865221517 : Int) * (20024061563270414878002688251614341754529003389722333487476135271708204151 : Int) = (61969957879046732689138344490988317422679688049261171162671342741133653 : Int) * 920578654052949225719529 * 21751603162980448960490903927420560537926147533919 := rfl
  have hBridge23 : ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH3) = N3.frac (61969957879046732689138344490988317422679688049261171162671342741133653) (20024061563270414878002688251614341754529003389722333487476135271708204151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20024061563270414878002688251614341754529003389722333487476135271708204151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100120307816352074390013441258071708772645016948611667437380676358541020755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20024061563270414878002688251614341754529003389722333487476135271708204151 + (61969957879046732689138344490988317422679688049261171162671342741133653 : Int) * 5) * (100120307816352074390013441258071708772645016948611667437380676358541020755 : Int) = (20333911352665648541448379974069283341642401829968639343289491985413872416 : Int) * 5 * 20024061563270414878002688251614341754529003389722333487476135271708204151 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH3)) = N3.frac (20333911352665648541448379974069283341642401829968639343289491985413872416) (100120307816352074390013441258071708772645016948611667437380676358541020755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100120307816352074390013441258071708772645016948611667437380676358541020755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100120307816352074390013441258071708772645016948611667437380676358541020755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20333911352665648541448379974069283341642401829968639343289491985413872416 : Int) * 100120307816352074390013441258071708772645016948611667437380676358541020755 = (20333911352665648541448379974069283341642401829968639343289491985413872416 : Int) * 100120307816352074390013441258071708772645016948611667437380676358541020755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH3)) = q11EdgeS000G009082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F04LogY ^ 2) 2 3 q11EdgeS000G009082F04LogH3 q11EdgeS000G009082F04LogH2 q11EdgeS000G009082F04LogH3_exact hBridge32
theorem q11EdgeS000G009082F04LogH1_exact : hsum (q11EdgeS000G009082F04LogY ^ 2) 1 5 = q11EdgeS000G009082F04LogH1 := by
  have hBridge1 : q11EdgeS000G009082F04LogY = N3.frac (-140043726253) (959467901523) := rfl
  have hInt2 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140043726253 : Int) * (-140043726253 : Int) * (920578654052949225719529 : Int) = (19612245262825201420009 : Int) * 959467901523 * 959467901523 := rfl
  have hBridge6 : (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) = N3.frac (19612245262825201420009) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F04LogY ^ 2) = (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) := pow_two q11EdgeS000G009082F04LogY
  have hBridge8 : (q11EdgeS000G009082F04LogY ^ 2) = N3.frac (19612245262825201420009) (920578654052949225719529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F04LogH1 = N3.frac (31121666394249145985780799827977571269715517984225257977645685413556660797456504788315526421513209) (92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F04LogH2 = N3.frac (20333911352665648541448379974069283341642401829968639343289491985413872416) (100120307816352074390013441258071708772645016948611667437380676358541020755) := rfl
  have hInt19 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100120307816352074390013441258071708772645016948611667437380676358541020755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19612245262825201420009 : Int) * (20333911352665648541448379974069283341642401829968639343289491985413872416 : Int) * (92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395 : Int) = (398793656601024449199735019927814107925036293799774855241391632043340266411300245225250755571744 : Int) * 920578654052949225719529 * 100120307816352074390013441258071708772645016948611667437380676358541020755 := rfl
  have hBridge23 : ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH2) = N3.frac (398793656601024449199735019927814107925036293799774855241391632043340266411300245225250755571744) (92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395 + (398793656601024449199735019927814107925036293799774855241391632043340266411300245225250755571744 : Int) * 3) * (92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395 : Int) = (31121666394249145985780799827977571269715517984225257977645685413556660797456504788315526421513209 : Int) * 3 * 92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH2)) = N3.frac (31121666394249145985780799827977571269715517984225257977645685413556660797456504788315526421513209) (92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31121666394249145985780799827977571269715517984225257977645685413556660797456504788315526421513209 : Int) * 92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395 = (31121666394249145985780799827977571269715517984225257977645685413556660797456504788315526421513209 : Int) * 92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH2)) = q11EdgeS000G009082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F04LogY ^ 2) 1 4 q11EdgeS000G009082F04LogH2 q11EdgeS000G009082F04LogH1 q11EdgeS000G009082F04LogH2_exact hBridge32
theorem q11EdgeS000G009082F04LogH0_exact : hsum (q11EdgeS000G009082F04LogY ^ 2) 0 6 = q11EdgeS000G009082F04LogH0 := by
  have hBridge1 : q11EdgeS000G009082F04LogY = N3.frac (-140043726253) (959467901523) := rfl
  have hInt2 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140043726253 : Int) * (-140043726253 : Int) * (920578654052949225719529 : Int) = (19612245262825201420009 : Int) * 959467901523 * 959467901523 := rfl
  have hBridge6 : (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) = N3.frac (19612245262825201420009) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F04LogY ^ 2) = (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) := pow_two q11EdgeS000G009082F04LogY
  have hBridge8 : (q11EdgeS000G009082F04LogY ^ 2) = N3.frac (19612245262825201420009) (920578654052949225719529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F04LogH0 = N3.frac (85458828254704304600045664557884242151468162110441695689710829250866089613047541615734945951948735149598658096614814508836) (84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F04LogH1 = N3.frac (31121666394249145985780799827977571269715517984225257977645685413556660797456504788315526421513209) (92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395) := rfl
  have hInt19 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19612245262825201420009 : Int) * (31121666394249145985780799827977571269715517984225257977645685413556660797456504788315526421513209 : Int) * (84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955 : Int) = (610365754311839080708756580895625395317400366412369853090854955811646706475396532594962946108090128434840816353350398881 : Int) * 920578654052949225719529 * 92168618212944364609743194424149271485371445071276449367212881344539961593135613629270826997824395 := rfl
  have hBridge23 : ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH1) = N3.frac (610365754311839080708756580895625395317400366412369853090854955811646706475396532594962946108090128434840816353350398881) (84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955 + (610365754311839080708756580895625395317400366412369853090854955811646706475396532594962946108090128434840816353350398881 : Int) * 1) * (84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955 : Int) = (85458828254704304600045664557884242151468162110441695689710829250866089613047541615734945951948735149598658096614814508836 : Int) * 1 * 84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH1)) = N3.frac (85458828254704304600045664557884242151468162110441695689710829250866089613047541615734945951948735149598658096614814508836) (84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85458828254704304600045664557884242151468162110441695689710829250866089613047541615734945951948735149598658096614814508836 : Int) * 84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955 = (85458828254704304600045664557884242151468162110441695689710829250866089613047541615734945951948735149598658096614814508836 : Int) * 84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082F04LogY ^ 2) * q11EdgeS000G009082F04LogH1)) = q11EdgeS000G009082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F04LogY ^ 2) 0 5 q11EdgeS000G009082F04LogH1 q11EdgeS000G009082F04LogH0 q11EdgeS000G009082F04LogH1_exact hBridge32
theorem q11EdgeS000G009082F04LogP0_exact : (q11EdgeS000G009082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082F04LogP0 := by
  have hBridge1 : q11EdgeS000G009082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082F04LogP1_exact : (q11EdgeS000G009082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082F04LogP1 := by
  have hBridge1 : q11EdgeS000G009082F04LogP1 = N3.frac (19612245262825201420009) (920578654052949225719529) := rfl
  have hBridge2 : q11EdgeS000G009082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082F04LogY = N3.frac (-140043726253) (959467901523) := rfl
  have hInt4 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140043726253 : Int) * (-140043726253 : Int) * (920578654052949225719529 : Int) = (19612245262825201420009 : Int) * 959467901523 * 959467901523 := rfl
  have hBridge8 : (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) = N3.frac (19612245262825201420009) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F04LogY ^ 2) = (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) := pow_two q11EdgeS000G009082F04LogY
  have hBridge10 : (q11EdgeS000G009082F04LogY ^ 2) = N3.frac (19612245262825201420009) (920578654052949225719529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19612245262825201420009 : Int) * (920578654052949225719529 : Int) = (19612245262825201420009 : Int) * 1 * 920578654052949225719529 := rfl
  have hBridge15 : (q11EdgeS000G009082F04LogP0 * (q11EdgeS000G009082F04LogY ^ 2)) = N3.frac (19612245262825201420009) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19612245262825201420009 : Int) * 920578654052949225719529 = (19612245262825201420009 : Int) * 920578654052949225719529 := rfl
  have hBridge19 : (q11EdgeS000G009082F04LogP0 * (q11EdgeS000G009082F04LogY ^ 2)) = q11EdgeS000G009082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F04LogY ^ 2) 0 q11EdgeS000G009082F04LogP0 q11EdgeS000G009082F04LogP1 q11EdgeS000G009082F04LogP0_exact hBridge19
theorem q11EdgeS000G009082F04LogP2_exact : (q11EdgeS000G009082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082F04LogP2 := by
  have hBridge1 : q11EdgeS000G009082F04LogP2 = N3.frac (384640164249209553924215321878300870025560081) (847465058297939569889255997172229631347771981841) := rfl
  have hBridge2 : q11EdgeS000G009082F04LogP1 = N3.frac (19612245262825201420009) (920578654052949225719529) := rfl
  have hBridge3 : q11EdgeS000G009082F04LogY = N3.frac (-140043726253) (959467901523) := rfl
  have hInt4 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140043726253 : Int) * (-140043726253 : Int) * (920578654052949225719529 : Int) = (19612245262825201420009 : Int) * 959467901523 * 959467901523 := rfl
  have hBridge8 : (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) = N3.frac (19612245262825201420009) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F04LogY ^ 2) = (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) := pow_two q11EdgeS000G009082F04LogY
  have hBridge10 : (q11EdgeS000G009082F04LogY ^ 2) = N3.frac (19612245262825201420009) (920578654052949225719529) := hBridge9.trans hBridge8
  have hInt11 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (847465058297939569889255997172229631347771981841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19612245262825201420009 : Int) * (19612245262825201420009 : Int) * (847465058297939569889255997172229631347771981841 : Int) = (384640164249209553924215321878300870025560081 : Int) * 920578654052949225719529 * 920578654052949225719529 := rfl
  have hBridge15 : (q11EdgeS000G009082F04LogP1 * (q11EdgeS000G009082F04LogY ^ 2)) = N3.frac (384640164249209553924215321878300870025560081) (847465058297939569889255997172229631347771981841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (847465058297939569889255997172229631347771981841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (847465058297939569889255997172229631347771981841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (384640164249209553924215321878300870025560081 : Int) * 847465058297939569889255997172229631347771981841 = (384640164249209553924215321878300870025560081 : Int) * 847465058297939569889255997172229631347771981841 := rfl
  have hBridge19 : (q11EdgeS000G009082F04LogP1 * (q11EdgeS000G009082F04LogY ^ 2)) = q11EdgeS000G009082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F04LogY ^ 2) 1 q11EdgeS000G009082F04LogP1 q11EdgeS000G009082F04LogP2 q11EdgeS000G009082F04LogP1_exact hBridge19
theorem q11EdgeS000G009082F04LogP3_exact : (q11EdgeS000G009082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082F04LogP3 := by
  have hBridge1 : q11EdgeS000G009082F04LogP3 = N3.frac (7543657239188867470926268172829583120754317400517818544966745060729) (780158242724821358883221620192766561864766365833337668343226049547072889) := rfl
  have hBridge2 : q11EdgeS000G009082F04LogP2 = N3.frac (384640164249209553924215321878300870025560081) (847465058297939569889255997172229631347771981841) := rfl
  have hBridge3 : q11EdgeS000G009082F04LogY = N3.frac (-140043726253) (959467901523) := rfl
  have hInt4 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140043726253 : Int) * (-140043726253 : Int) * (920578654052949225719529 : Int) = (19612245262825201420009 : Int) * 959467901523 * 959467901523 := rfl
  have hBridge8 : (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) = N3.frac (19612245262825201420009) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F04LogY ^ 2) = (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) := pow_two q11EdgeS000G009082F04LogY
  have hBridge10 : (q11EdgeS000G009082F04LogY ^ 2) = N3.frac (19612245262825201420009) (920578654052949225719529) := hBridge9.trans hBridge8
  have hInt11 : (847465058297939569889255997172229631347771981841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (780158242724821358883221620192766561864766365833337668343226049547072889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384640164249209553924215321878300870025560081 : Int) * (19612245262825201420009 : Int) * (780158242724821358883221620192766561864766365833337668343226049547072889 : Int) = (7543657239188867470926268172829583120754317400517818544966745060729 : Int) * 847465058297939569889255997172229631347771981841 * 920578654052949225719529 := rfl
  have hBridge15 : (q11EdgeS000G009082F04LogP2 * (q11EdgeS000G009082F04LogY ^ 2)) = N3.frac (7543657239188867470926268172829583120754317400517818544966745060729) (780158242724821358883221620192766561864766365833337668343226049547072889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (780158242724821358883221620192766561864766365833337668343226049547072889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (780158242724821358883221620192766561864766365833337668343226049547072889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7543657239188867470926268172829583120754317400517818544966745060729 : Int) * 780158242724821358883221620192766561864766365833337668343226049547072889 = (7543657239188867470926268172829583120754317400517818544966745060729 : Int) * 780158242724821358883221620192766561864766365833337668343226049547072889 := rfl
  have hBridge19 : (q11EdgeS000G009082F04LogP2 * (q11EdgeS000G009082F04LogY ^ 2)) = q11EdgeS000G009082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F04LogY ^ 2) 2 q11EdgeS000G009082F04LogP2 q11EdgeS000G009082F04LogP3 q11EdgeS000G009082F04LogP2_exact hBridge19
theorem q11EdgeS000G009082F04LogP4_exact : (q11EdgeS000G009082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082F04LogP4 := by
  have hBridge1 : q11EdgeS000G009082F04LogP4 = N3.frac (147948055953658903445659451724271253712207149127159703543224581220057784759794257740726561) (718197025035930113842154761746617699886011260295660644419840633853558142284173612695616833749281) := rfl
  have hBridge2 : q11EdgeS000G009082F04LogP3 = N3.frac (7543657239188867470926268172829583120754317400517818544966745060729) (780158242724821358883221620192766561864766365833337668343226049547072889) := rfl
  have hBridge3 : q11EdgeS000G009082F04LogY = N3.frac (-140043726253) (959467901523) := rfl
  have hInt4 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140043726253 : Int) * (-140043726253 : Int) * (920578654052949225719529 : Int) = (19612245262825201420009 : Int) * 959467901523 * 959467901523 := rfl
  have hBridge8 : (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) = N3.frac (19612245262825201420009) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F04LogY ^ 2) = (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) := pow_two q11EdgeS000G009082F04LogY
  have hBridge10 : (q11EdgeS000G009082F04LogY ^ 2) = N3.frac (19612245262825201420009) (920578654052949225719529) := hBridge9.trans hBridge8
  have hInt11 : (780158242724821358883221620192766561864766365833337668343226049547072889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (718197025035930113842154761746617699886011260295660644419840633853558142284173612695616833749281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7543657239188867470926268172829583120754317400517818544966745060729 : Int) * (19612245262825201420009 : Int) * (718197025035930113842154761746617699886011260295660644419840633853558142284173612695616833749281 : Int) = (147948055953658903445659451724271253712207149127159703543224581220057784759794257740726561 : Int) * 780158242724821358883221620192766561864766365833337668343226049547072889 * 920578654052949225719529 := rfl
  have hBridge15 : (q11EdgeS000G009082F04LogP3 * (q11EdgeS000G009082F04LogY ^ 2)) = N3.frac (147948055953658903445659451724271253712207149127159703543224581220057784759794257740726561) (718197025035930113842154761746617699886011260295660644419840633853558142284173612695616833749281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (718197025035930113842154761746617699886011260295660644419840633853558142284173612695616833749281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (718197025035930113842154761746617699886011260295660644419840633853558142284173612695616833749281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147948055953658903445659451724271253712207149127159703543224581220057784759794257740726561 : Int) * 718197025035930113842154761746617699886011260295660644419840633853558142284173612695616833749281 = (147948055953658903445659451724271253712207149127159703543224581220057784759794257740726561 : Int) * 718197025035930113842154761746617699886011260295660644419840633853558142284173612695616833749281 := rfl
  have hBridge19 : (q11EdgeS000G009082F04LogP3 * (q11EdgeS000G009082F04LogY ^ 2)) = q11EdgeS000G009082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F04LogY ^ 2) 3 q11EdgeS000G009082F04LogP3 q11EdgeS000G009082F04LogP4 q11EdgeS000G009082F04LogP3_exact hBridge19
theorem q11EdgeS000G009082F04LogP5_exact : (q11EdgeS000G009082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082F04LogP5 := by
  have hBridge1 : q11EdgeS000G009082F04LogP5 = N3.frac (2901593559521344666526780370367440628550335594125677383410224717507804861655076777167188420868135680288583159049) (661156850652408822228599282937573637060915026576851889635999799701722931739523208440051815629927104061016758028011408649) := rfl
  have hBridge2 : q11EdgeS000G009082F04LogP4 = N3.frac (147948055953658903445659451724271253712207149127159703543224581220057784759794257740726561) (718197025035930113842154761746617699886011260295660644419840633853558142284173612695616833749281) := rfl
  have hBridge3 : q11EdgeS000G009082F04LogY = N3.frac (-140043726253) (959467901523) := rfl
  have hInt4 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140043726253 : Int) * (-140043726253 : Int) * (920578654052949225719529 : Int) = (19612245262825201420009 : Int) * 959467901523 * 959467901523 := rfl
  have hBridge8 : (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) = N3.frac (19612245262825201420009) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F04LogY ^ 2) = (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) := pow_two q11EdgeS000G009082F04LogY
  have hBridge10 : (q11EdgeS000G009082F04LogY ^ 2) = N3.frac (19612245262825201420009) (920578654052949225719529) := hBridge9.trans hBridge8
  have hInt11 : (718197025035930113842154761746617699886011260295660644419840633853558142284173612695616833749281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (661156850652408822228599282937573637060915026576851889635999799701722931739523208440051815629927104061016758028011408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147948055953658903445659451724271253712207149127159703543224581220057784759794257740726561 : Int) * (19612245262825201420009 : Int) * (661156850652408822228599282937573637060915026576851889635999799701722931739523208440051815629927104061016758028011408649 : Int) = (2901593559521344666526780370367440628550335594125677383410224717507804861655076777167188420868135680288583159049 : Int) * 718197025035930113842154761746617699886011260295660644419840633853558142284173612695616833749281 * 920578654052949225719529 := rfl
  have hBridge15 : (q11EdgeS000G009082F04LogP4 * (q11EdgeS000G009082F04LogY ^ 2)) = N3.frac (2901593559521344666526780370367440628550335594125677383410224717507804861655076777167188420868135680288583159049) (661156850652408822228599282937573637060915026576851889635999799701722931739523208440051815629927104061016758028011408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (661156850652408822228599282937573637060915026576851889635999799701722931739523208440051815629927104061016758028011408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (661156850652408822228599282937573637060915026576851889635999799701722931739523208440051815629927104061016758028011408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2901593559521344666526780370367440628550335594125677383410224717507804861655076777167188420868135680288583159049 : Int) * 661156850652408822228599282937573637060915026576851889635999799701722931739523208440051815629927104061016758028011408649 = (2901593559521344666526780370367440628550335594125677383410224717507804861655076777167188420868135680288583159049 : Int) * 661156850652408822228599282937573637060915026576851889635999799701722931739523208440051815629927104061016758028011408649 := rfl
  have hBridge19 : (q11EdgeS000G009082F04LogP4 * (q11EdgeS000G009082F04LogY ^ 2)) = q11EdgeS000G009082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F04LogY ^ 2) 4 q11EdgeS000G009082F04LogP4 q11EdgeS000G009082F04LogP5 q11EdgeS000G009082F04LogP4_exact hBridge19
theorem q11EdgeS000G009082F04LogP6_exact : (q11EdgeS000G009082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082F04LogP6 := by
  have hBridge1 : q11EdgeS000G009082F04LogP6 = N3.frac (56906764542366606049564800796016460398006700136180007734733742773896867321872576456621664039514639075815359745666360729595917898011441) (608646883691481278746136527305280877147843732090088690067367084207509082773966914107420995230876052817718310791781446178255437712259867878806321) := rfl
  have hBridge2 : q11EdgeS000G009082F04LogP5 = N3.frac (2901593559521344666526780370367440628550335594125677383410224717507804861655076777167188420868135680288583159049) (661156850652408822228599282937573637060915026576851889635999799701722931739523208440051815629927104061016758028011408649) := rfl
  have hBridge3 : q11EdgeS000G009082F04LogY = N3.frac (-140043726253) (959467901523) := rfl
  have hInt4 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140043726253 : Int) * (-140043726253 : Int) * (920578654052949225719529 : Int) = (19612245262825201420009 : Int) * 959467901523 * 959467901523 := rfl
  have hBridge8 : (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) = N3.frac (19612245262825201420009) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F04LogY ^ 2) = (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) := pow_two q11EdgeS000G009082F04LogY
  have hBridge10 : (q11EdgeS000G009082F04LogY ^ 2) = N3.frac (19612245262825201420009) (920578654052949225719529) := hBridge9.trans hBridge8
  have hInt11 : (661156850652408822228599282937573637060915026576851889635999799701722931739523208440051815629927104061016758028011408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608646883691481278746136527305280877147843732090088690067367084207509082773966914107420995230876052817718310791781446178255437712259867878806321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2901593559521344666526780370367440628550335594125677383410224717507804861655076777167188420868135680288583159049 : Int) * (19612245262825201420009 : Int) * (608646883691481278746136527305280877147843732090088690067367084207509082773966914107420995230876052817718310791781446178255437712259867878806321 : Int) = (56906764542366606049564800796016460398006700136180007734733742773896867321872576456621664039514639075815359745666360729595917898011441 : Int) * 661156850652408822228599282937573637060915026576851889635999799701722931739523208440051815629927104061016758028011408649 * 920578654052949225719529 := rfl
  have hBridge15 : (q11EdgeS000G009082F04LogP5 * (q11EdgeS000G009082F04LogY ^ 2)) = N3.frac (56906764542366606049564800796016460398006700136180007734733742773896867321872576456621664039514639075815359745666360729595917898011441) (608646883691481278746136527305280877147843732090088690067367084207509082773966914107420995230876052817718310791781446178255437712259867878806321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608646883691481278746136527305280877147843732090088690067367084207509082773966914107420995230876052817718310791781446178255437712259867878806321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608646883691481278746136527305280877147843732090088690067367084207509082773966914107420995230876052817718310791781446178255437712259867878806321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56906764542366606049564800796016460398006700136180007734733742773896867321872576456621664039514639075815359745666360729595917898011441 : Int) * 608646883691481278746136527305280877147843732090088690067367084207509082773966914107420995230876052817718310791781446178255437712259867878806321 = (56906764542366606049564800796016460398006700136180007734733742773896867321872576456621664039514639075815359745666360729595917898011441 : Int) * 608646883691481278746136527305280877147843732090088690067367084207509082773966914107420995230876052817718310791781446178255437712259867878806321 := rfl
  have hBridge19 : (q11EdgeS000G009082F04LogP5 * (q11EdgeS000G009082F04LogY ^ 2)) = q11EdgeS000G009082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F04LogY ^ 2) 5 q11EdgeS000G009082F04LogP5 q11EdgeS000G009082F04LogP6 q11EdgeS000G009082F04LogP5_exact hBridge19
def q11EdgeS000G009082F04LogPositive : QI := ⟨((4249462430787 : Rat) / 1099511627776), ((4249462430851 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082F04LogPositive_exact : logPos q11EdgeS000G009082F04LogArgument q11EdgeS000G009082F04LogK = q11EdgeS000G009082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082F04LogArgument q11EdgeS000G009082F04LogK q11EdgeS000G009082F04LogDown q11EdgeS000G009082F04LogUp q11EdgeS000G009082F04LogY q11EdgeS000G009082F04LogH0 q11EdgeS000G009082F04LogP6 q11EdgeS000G009082F04LogPositive
    q11EdgeS000G009082F04LogDown_exact q11EdgeS000G009082F04LogUp_exact q11EdgeS000G009082F04LogY_exact q11EdgeS000G009082F04LogH0_exact q11EdgeS000G009082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F04LogDown = N3.frac (409712087635) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G009082F04LogUp = N3.frac (819424175271) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082F04LogY = N3.frac (-140043726253) (959467901523) := rfl
  have hBridge7 : q11EdgeS000G009082F04LogH0 = N3.frac (85458828254704304600045664557884242151468162110441695689710829250866089613047541615734945951948735149598658096614814508836) (84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955) := rfl
  have hBridge8 : q11EdgeS000G009082F04LogP6 = N3.frac (56906764542366606049564800796016460398006700136180007734733742773896867321872576456621664039514639075815359745666360729595917898011441) (608646883691481278746136527305280877147843732090088690067367084207509082773966914107420995230876052817718310791781446178255437712259867878806321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409712087635 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409712087634 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959467901523 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959467901522 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140043726253 : Int) * 1 < (0 : Int) * 959467901523 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140043726252 rfl
  have hBridge16 : q11EdgeS000G009082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G009082F04LogY) = N3.frac (140043726253) (959467901523) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140043726253) (959467901523))
  have hInt18 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81409376262704516455758317475124627291882446773561764935034173084102087572606588788125021862271805530996805689108672138342102783961465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140043726253 : Int) * (85458828254704304600045664557884242151468162110441695689710829250866089613047541615734945951948735149598658096614814508836 : Int) * (81409376262704516455758317475124627291882446773561764935034173084102087572606588788125021862271805530996805689108672138342102783961465 : Int) = (-11967972750003951392869523698643805080722571056639723584086993400337915716930196615108610088300459157179993477298467109059801433671508 : Int) * 959467901523 * 84848462500392465519336907976988616756150761744029325836619974295054442906572145083139983005840645021163817280261464109955 := rfl
  have hBridge22 : (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogH0) = N3.frac (-11967972750003951392869523698643805080722571056639723584086993400337915716930196615108610088300459157179993477298467109059801433671508) (81409376262704516455758317475124627291882446773561764935034173084102087572606588788125021862271805530996805689108672138342102783961465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (81409376262704516455758317475124627291882446773561764935034173084102087572606588788125021862271805530996805689108672138342102783961465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81409376262704516455758317475124627291882446773561764935034173084102087572606588788125021862271805530996805689108672138342102783961465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11967972750003951392869523698643805080722571056639723584086993400337915716930196615108610088300459157179993477298467109059801433671508 : Int) * (81409376262704516455758317475124627291882446773561764935034173084102087572606588788125021862271805530996805689108672138342102783961465 : Int) = (-23935945500007902785739047397287610161445142113279447168173986800675831433860393230217220176600918314359986954596934218119602867343016 : Int) * 1 * 81409376262704516455758317475124627291882446773561764935034173084102087572606588788125021862271805530996805689108672138342102783961465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogH0)) = N3.frac (-23935945500007902785739047397287610161445142113279447168173986800675831433860393230217220176600918314359986954596934218119602867343016) (81409376262704516455758317475124627291882446773561764935034173084102087572606588788125021862271805530996805689108672138342102783961465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (608646883691481278746136527305280877147843732090088690067367084207509082773966914107420995230876052817718310791781446178255437712259867878806321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (583977148263978994269996234497256433193142391052806010245892629786301973128100542812879206895680837293929498888322868759496913014845811323727534096017926883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140043726253 : Int) * (56906764542366606049564800796016460398006700136180007734733742773896867321872576456621664039514639075815359745666360729595917898011441 : Int) * (583977148263978994269996234497256433193142391052806010245892629786301973128100542812879206895680837293929498888322868759496913014845811323727534096017926883 : Int) = (7969435355515115798373946712461805672860465740731050824334474912869729761278584336638937047939122289719583152994815525086280081415377416466060573 : Int) * 959467901523 * 608646883691481278746136527305280877147843732090088690067367084207509082773966914107420995230876052817718310791781446178255437712259867878806321 := rfl
  have hBridge32 : ((-q11EdgeS000G009082F04LogY) * q11EdgeS000G009082F04LogP6) = N3.frac (7969435355515115798373946712461805672860465740731050824334474912869729761278584336638937047939122289719583152994815525086280081415377416466060573) (583977148263978994269996234497256433193142391052806010245892629786301973128100542812879206895680837293929498888322868759496913014845811323727534096017926883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959467901523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140043726253 : Int) * (-140043726253 : Int) * (920578654052949225719529 : Int) = (19612245262825201420009 : Int) * 959467901523 * 959467901523 := rfl
  have hBridge37 : (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) = N3.frac (19612245262825201420009) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G009082F04LogY ^ 2) = (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogY) := pow_two q11EdgeS000G009082F04LogY
  have hBridge39 : (q11EdgeS000G009082F04LogY ^ 2) = N3.frac (19612245262825201420009) (920578654052949225719529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 920578654052949225719529 - (19612245262825201420009 : Int) * 1) * (920578654052949225719529 : Int) = (900966408790124024299520 : Int) * 1 * 920578654052949225719529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G009082F04LogY ^ 2)) = N3.frac (900966408790124024299520) (920578654052949225719529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (583977148263978994269996234497256433193142391052806010245892629786301973128100542812879206895680837293929498888322868759496913014845811323727534096017926883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (920578654052949225719529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (571535948363009271778623679908232997511037537366276694538819438401004615534993232826404997720308445545418992186554616309095301275412500394513106591589335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900966408790124024299520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7969435355515115798373946712461805672860465740731050824334474912869729761278584336638937047939122289719583152994815525086280081415377416466060573 : Int) * 920578654052949225719529 * (571535948363009271778623679908232997511037537366276694538819438401004615534993232826404997720308445545418992186554616309095301275412500394513106591589335040 : Int) = (7969435355515115798373946712461805672860465740731050824334474912869729761278584336638937047939122289719583152994815525086280081415377416466060573 : Int) * 583977148263978994269996234497256433193142391052806010245892629786301973128100542812879206895680837293929498888322868759496913014845811323727534096017926883 * (900966408790124024299520 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G009082F04LogY) * q11EdgeS000G009082F04LogP6) / ((1 : Rat) - (q11EdgeS000G009082F04LogY ^ 2))) = N3.frac (7969435355515115798373946712461805672860465740731050824334474912869729761278584336638937047939122289719583152994815525086280081415377416466060573) (571535948363009271778623679908232997511037537366276694538819438401004615534993232826404997720308445545418992186554616309095301275412500394513106591589335040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (571535948363009271778623679908232997511037537366276694538819438401004615534993232826404997720308445545418992186554616309095301275412500394513106591589335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (285767974181504635889311839954116498755518768683138347269409719200502307767496616413202498860154222772709496093277308154547650637706250197256553295794667520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7969435355515115798373946712461805672860465740731050824334474912869729761278584336638937047939122289719583152994815525086280081415377416466060573 : Int) * (285767974181504635889311839954116498755518768683138347269409719200502307767496616413202498860154222772709496093277308154547650637706250197256553295794667520 : Int) = (7969435355515115798373946712461805672860465740731050824334474912869729761278584336638937047939122289719583152994815525086280081415377416466060573 : Int) * 1 * 571535948363009271778623679908232997511037537366276694538819438401004615534993232826404997720308445545418992186554616309095301275412500394513106591589335040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G009082F04LogY) * q11EdgeS000G009082F04LogP6) / ((1 : Rat) - (q11EdgeS000G009082F04LogY ^ 2)))) = N3.frac (7969435355515115798373946712461805672860465740731050824334474912869729761278584336638937047939122289719583152994815525086280081415377416466060573) (285767974181504635889311839954116498755518768683138347269409719200502307767496616413202498860154222772709496093277308154547650637706250197256553295794667520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G009082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G009082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G009082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G009082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819424175271 : Int) * 549755813888 - (409712087635 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G009082F04LogUp - q11EdgeS000G009082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819424175270 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409712087635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (819424175270 : Int) = (1 : Int) * 1099511627776 * (409712087635 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G009082F04LogUp - q11EdgeS000G009082F04LogDown) / q11EdgeS000G009082F04LogDown) = N3.frac (1) (819424175270) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (81409376262704516455758317475124627291882446773561764935034173084102087572606588788125021862271805530996805689108672138342102783961465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (285767974181504635889311839954116498755518768683138347269409719200502307767496616413202498860154222772709496093277308154547650637706250197256553295794667520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22004134011975856963477011676466970404174945188601652739744548378438677698097239463816592412231875153498631199182352727900169099103381265188754603776189399040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-23935945500007902785739047397287610161445142113279447168173986800675831433860393230217220176600918314359986954596934218119602867343016 : Int) * 285767974181504635889311839954116498755518768683138347269409719200502307767496616413202498860154222772709496093277308154547650637706250197256553295794667520 - (7969435355515115798373946712461805672860465740731050824334474912869729761278584336638937047939122289719583152994815525086280081415377416466060573 : Int) * 81409376262704516455758317475124627291882446773561764935034173084102087572606588788125021862271805530996805689108672138342102783961465) * (22004134011975856963477011676466970404174945188601652739744548378438677698097239463816592412231875153498631199182352727900169099103381265188754603776189399040 : Int) = (-6469644858055121440882884037246977913634869781227502747842618435161797873769879523829115405903810673751783098311300655075274404902053275442398093380775909817 : Int) * 81409376262704516455758317475124627291882446773561764935034173084102087572606588788125021862271805530996805689108672138342102783961465 * 285767974181504635889311839954116498755518768683138347269409719200502307767496616413202498860154222772709496093277308154547650637706250197256553295794667520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082F04LogY) * q11EdgeS000G009082F04LogP6) / ((1 : Rat) - (q11EdgeS000G009082F04LogY ^ 2))))) = N3.frac (-6469644858055121440882884037246977913634869781227502747842618435161797873769879523829115405903810673751783098311300655075274404902053275442398093380775909817) (22004134011975856963477011676466970404174945188601652739744548378438677698097239463816592412231875153498631199182352727900169099103381265188754603776189399040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G009082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22004134011975856963477011676466970404174945188601652739744548378438677698097239463816592412231875153498631199182352727900169099103381265188754603776189399040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2098477746198259064052296798369118729035849112377324365591482961505763788041805216199549905036151423787940139692530892171875867758119703787684879663104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6469644858055121440882884037246977913634869781227502747842618435161797873769879523829115405903810673751783098311300655075274404902053275442398093380775909817 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 22004134011975856963477011676466970404174945188601652739744548378438677698097239463816592412231875153498631199182352727900169099103381265188754603776189399040) * (2098477746198259064052296798369118729035849112377324365591482961505763788041805216199549905036151423787940139692530892171875867758119703787684879663104000000000000000000000 : Int) = (8110330185730977746940189996591678209993742844167065342416766598477491103576918015201030672350470545085963009775517315011346466472473851055574054086527924904620542638386583 : Int) * 22004134011975856963477011676466970404174945188601652739744548378438677698097239463816592412231875153498631199182352727900169099103381265188754603776189399040 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082F04LogY) * q11EdgeS000G009082F04LogP6) / ((1 : Rat) - (q11EdgeS000G009082F04LogY ^ 2))))) + ((q11EdgeS000G009082F04LogK : Rat) * L2.lo)) = N3.frac (8110330185730977746940189996591678209993742844167065342416766598477491103576918015201030672350470545085963009775517315011346466472473851055574054086527924904620542638386583) (2098477746198259064052296798369118729035849112377324365591482961505763788041805216199549905036151423787940139692530892171875867758119703787684879663104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (81409376262704516455758317475124627291882446773561764935034173084102087572606588788125021862271805530996805689108672138342102783961465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (285767974181504635889311839954116498755518768683138347269409719200502307767496616413202498860154222772709496093277308154547650637706250197256553295794667520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4400826802395171392695402335293394080834989037720330547948909675687735539619447892763318482446375030699726239836470545580033819820676253037750920755237879808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-23935945500007902785739047397287610161445142113279447168173986800675831433860393230217220176600918314359986954596934218119602867343016 : Int) * 285767974181504635889311839954116498755518768683138347269409719200502307767496616413202498860154222772709496093277308154547650637706250197256553295794667520 + (7969435355515115798373946712461805672860465740731050824334474912869729761278584336638937047939122289719583152994815525086280081415377416466060573 : Int) * 81409376262704516455758317475124627291882446773561764935034173084102087572606588788125021862271805530996805689108672138342102783961465) * (4400826802395171392695402335293394080834989037720330547948909675687735539619447892763318482446375030699726239836470545580033819820676253037750920755237879808 : Int) = (-1293928971365565679226711240859478023983150341521398204754007321642857747437588228118442683612282873673831653138896969902814562807753228580885994249000516315 : Int) * 81409376262704516455758317475124627291882446773561764935034173084102087572606588788125021862271805530996805689108672138342102783961465 * 285767974181504635889311839954116498755518768683138347269409719200502307767496616413202498860154222772709496093277308154547650637706250197256553295794667520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082F04LogY) * q11EdgeS000G009082F04LogP6) / ((1 : Rat) - (q11EdgeS000G009082F04LogY ^ 2))))) = N3.frac (-1293928971365565679226711240859478023983150341521398204754007321642857747437588228118442683612282873673831653138896969902814562807753228580885994249000516315) (4400826802395171392695402335293394080834989037720330547948909675687735539619447892763318482446375030699726239836470545580033819820676253037750920755237879808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4400826802395171392695402335293394080834989037720330547948909675687735539619447892763318482446375030699726239836470545580033819820676253037750920755237879808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819424175270 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22004134011975856963477011676466970404174945188601652739744548378438677698097239463816592412231875153498631199182352727900169099103381265188754603776189399040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1293928971365565679226711240859478023983150341521398204754007321642857747437588228118442683612282873673831653138896969902814562807753228580885994249000516315 : Int) * 819424175270 + (1 : Int) * 4400826802395171392695402335293394080834989037720330547948909675687735539619447892763318482446375030699726239836470545580033819820676253037750920755237879808) * (22004134011975856963477011676466970404174945188601652739744548378438677698097239463816592412231875153498631199182352727900169099103381265188754603776189399040 : Int) = (-6469644856800975229390305674810876778135094128004342128653064435580790266426574976855918506753706164179123647760263804159946337989550215676245519750660286023 : Int) * 4400826802395171392695402335293394080834989037720330547948909675687735539619447892763318482446375030699726239836470545580033819820676253037750920755237879808 * 819424175270 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082F04LogY) * q11EdgeS000G009082F04LogP6) / ((1 : Rat) - (q11EdgeS000G009082F04LogY ^ 2))))) + ((q11EdgeS000G009082F04LogUp - q11EdgeS000G009082F04LogDown) / q11EdgeS000G009082F04LogDown)) = N3.frac (-6469644856800975229390305674810876778135094128004342128653064435580790266426574976855918506753706164179123647760263804159946337989550215676245519750660286023) (22004134011975856963477011676466970404174945188601652739744548378438677698097239463816592412231875153498631199182352727900169099103381265188754603776189399040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G009082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22004134011975856963477011676466970404174945188601652739744548378438677698097239463816592412231875153498631199182352727900169099103381265188754603776189399040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2098477746198259064052296798369118729035849112377324365591482961505763788041805216199549905036151423787940139692530892171875867758119703787684879663104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6469644856800975229390305674810876778135094128004342128653064435580790266426574976855918506753706164179123647760263804159946337989550215676245519750660286023 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 22004134011975856963477011676466970404174945188601652739744548378438677698097239463816592412231875153498631199182352727900169099103381265188754603776189399040) * (2098477746198259064052296798369118729035849112377324365591482961505763788041805216199549905036151423787940139692530892171875867758119703787684879663104000000000000000000000 : Int) = (8110330185850582450044648153798018644762480420011063530589546031795878852655837601119822344612537190360655450287643102921456926191902597863965013656910606883335726623396457 : Int) * 22004134011975856963477011676466970404174945188601652739744548378438677698097239463816592412231875153498631199182352727900169099103381265188754603776189399040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082F04LogY) * q11EdgeS000G009082F04LogP6) / ((1 : Rat) - (q11EdgeS000G009082F04LogY ^ 2))))) + ((q11EdgeS000G009082F04LogUp - q11EdgeS000G009082F04LogDown) / q11EdgeS000G009082F04LogDown)) + ((q11EdgeS000G009082F04LogK : Rat) * L2.hi)) = N3.frac (8110330185850582450044648153798018644762480420011063530589546031795878852655837601119822344612537190360655450287643102921456926191902597863965013656910606883335726623396457) (2098477746198259064052296798369118729035849112377324365591482961505763788041805216199549905036151423787940139692530892171875867758119703787684879663104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2098477746198259064052296798369118729035849112377324365591482961505763788041805216199549905036151423787940139692530892171875867758119703787684879663104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249462430787 : Int) * 2098477746198259064052296798369118729035849112377324365591482961505763788041805216199549905036151423787940139692530892171875867758119703787684879663104000000000000000000000 ≤ (8110330185730977746940189996591678209993742844167065342416766598477491103576918015201030672350470545085963009775517315011346466472473851055574054086527924904620542638386583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1816540611012623179215109122122779417380794584068011862276310147245106108068936918730542545698105493332575543809098459611216057573804358450277986375974379940845616688529408 rfl
  have hInt115 : (8110330185730977746940189996591678209993742844167065342416766598477491103576918015201030672350470545085963009775517315011346466472473851055574054086527924904620542638386583 : Int) * 1099511627776 < ((4249462430787 : Int)+1) * 2098477746198259064052296798369118729035849112377324365591482961505763788041805216199549905036151423787940139692530892171875867758119703787684879663104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281937135185635884837187676246339311655054528309312503315172814260657679972868297469007359338045930455364595883432432560659810184315345337406893287129620059154383311470591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082F04LogY) * q11EdgeS000G009082F04LogP6) / ((1 : Rat) - (q11EdgeS000G009082F04LogY ^ 2))))) + ((q11EdgeS000G009082F04LogK : Rat) * L2.lo))) = N3.frac (4249462430787) 1099511627776 := root129_rdn_cert (4249462430787 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2098477746198259064052296798369118729035849112377324365591482961505763788041805216199549905036151423787940139692530892171875867758119703787684879663104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249462430851 : Int)-1) * 2098477746198259064052296798369118729035849112377324365591482961505763788041805216199549905036151423787940139692530892171875867758119703787684879663104000000000000000000000 < (8110330185850582450044648153798018644762480420011063530589546031795878852655837601119822344612537190360655450287643102921456926191902597863965013656910606883335726623396457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1119204400570291136345086965450497620933005422144042692128246834081506062413728414056903732193229719941818874291744986855818044953971752460198869258094908386378561861189631 rfl
  have hInt119 : (8110330185850582450044648153798018644762480420011063530589546031795878852655837601119822344612537190360655450287643102921456926191902597863965013656910606883335726623396457 : Int) * 1099511627776 ≤ (4249462430851 : Int) * 2098477746198259064052296798369118729035849112377324365591482961505763788041805216199549905036151423787940139692530892171875867758119703787684879663104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 979273345627967927707209832918621108102843690233281673463236127424257725628076802142646172842921703846121265400785905316057822804147951327486010405009091613621438138810368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082F04LogY) * q11EdgeS000G009082F04LogP6) / ((1 : Rat) - (q11EdgeS000G009082F04LogY ^ 2))))) + ((q11EdgeS000G009082F04LogUp - q11EdgeS000G009082F04LogDown) / q11EdgeS000G009082F04LogDown)) + ((q11EdgeS000G009082F04LogK : Rat) * L2.hi))) = N3.frac (4249462430851) 1099511627776 := root129_rup_cert (4249462430851 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G009082F04LogPositive.lo = N3.frac (4249462430787) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G009082F04LogPositive.hi = N3.frac (4249462430851) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249462430787 : Int) * 1099511627776 = (4249462430787 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082F04LogY) * q11EdgeS000G009082F04LogP6) / ((1 : Rat) - (q11EdgeS000G009082F04LogY ^ 2))))) + ((q11EdgeS000G009082F04LogK : Rat) * L2.lo))) = q11EdgeS000G009082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249462430851 : Int) * 1099511627776 = (4249462430851 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G009082F04LogY * q11EdgeS000G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082F04LogY) * q11EdgeS000G009082F04LogP6) / ((1 : Rat) - (q11EdgeS000G009082F04LogY ^ 2))))) + ((q11EdgeS000G009082F04LogUp - q11EdgeS000G009082F04LogDown) / q11EdgeS000G009082F04LogDown)) + ((q11EdgeS000G009082F04LogK : Rat) * L2.hi))) = q11EdgeS000G009082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G009082F04LogValue : QI := ⟨((4249462430787 : Rat) / 1099511627776), ((4249462430851 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082F04LogValue_exact : logI q11EdgeS000G009082F04LogArgument = q11EdgeS000G009082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082F04LogArgument q11EdgeS000G009082F04LogK q11EdgeS000G009082F04LogPositive q11EdgeS000G009082F04LogValue q11EdgeS000G009082F04LogK_exact q11EdgeS000G009082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F04LogArgument = N3.frac (74534108534723382034285569728115417955561321) (1562665922017164178753632733461558025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562665922017164178753632733461558025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562665922017164178753632733461558024999999 rfl
  have hInt7 : (0 : Int) * 1562665922017164178753632733461558025000000 < (74534108534723382034285569728115417955561321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74534108534723382034285569728115417955561320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082F04LogPositive.lo = N3.frac (4249462430787) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G009082F04LogPositive.hi = N3.frac (4249462430851) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G009082F04LogValue.lo = N3.frac (4249462430787) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G009082F04LogValue.hi = N3.frac (4249462430851) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249462430787 : Int) * 1099511627776 = (4249462430787 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G009082F04LogPositive.lo = q11EdgeS000G009082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249462430851 : Int) * 1099511627776 = (4249462430851 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G009082F04LogPositive.hi = q11EdgeS000G009082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082F04AtanMagnitude : Rat := ((8633288683372479345389 : Rat) / 20857715025000000000)
def q11EdgeS000G009082F04AtanReduced : Rat := ((20857715025000000000 : Rat) / 8633288683372479345389)
def q11EdgeS000G009082F04AtanRatio : Rat := ((20857715025000000000 : Rat) / 8633288683372479345389)
def q11EdgeS000G009082F04AtanDown : Rat := ((664095139 : Rat) / 274877906944)
def q11EdgeS000G009082F04AtanUp : Rat := ((2656380557 : Rat) / 1099511627776)
def q11EdgeS000G009082F04AtanIndex : Nat := 0
theorem q11EdgeS000G009082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082F04AtanArgument = q11EdgeS000G009082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082F04AtanArgument = N3.frac (8633288683372479345389) (20857715025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt5 : (0 : Int) * 20857715025000000000 ≤ (8633288683372479345389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633288683372479345389 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082F04AtanMagnitude = N3.frac (8633288683372479345389) (20857715025000000000) := rfl
  have hInt8 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8633288683372479345389 : Int) * 20857715025000000000 = (8633288683372479345389 : Int) * 20857715025000000000 := rfl
  have hBridge11 : q11EdgeS000G009082F04AtanArgument = q11EdgeS000G009082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082F04AtanMagnitude = q11EdgeS000G009082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G009082F04AtanMagnitude = N3.frac (8633288683372479345389) (20857715025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt5 : (1 : Int) * 20857715025000000000 < (8633288683372479345389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8612430968347479345388 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8633288683372479345389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8633288683372479345389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 20857715025000000000 * (8633288683372479345389 : Int) = (20857715025000000000 : Int) * 1 * (8633288683372479345389 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082F04AtanMagnitude) = N3.frac (20857715025000000000) (8633288683372479345389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082F04AtanReduced = N3.frac (20857715025000000000) (8633288683372479345389) := rfl
  have hInt14 : (8633288683372479345389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8633288683372479345389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (20857715025000000000 : Int) * 8633288683372479345389 = (20857715025000000000 : Int) * 8633288683372479345389 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082F04AtanMagnitude) = q11EdgeS000G009082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082F04AtanIndex_exact : atIdx q11EdgeS000G009082F04AtanReduced = q11EdgeS000G009082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G009082F04AtanReduced = N3.frac (20857715025000000000) (8633288683372479345389) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8633288683372479345389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8633288683372479345388 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (20857715025000000000 : Int) * 8 < (1 : Int) * 8633288683372479345389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8466426963172479345388 rfl
  have hBridge13 : q11EdgeS000G009082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082F04AtanIndex]
theorem q11EdgeS000G009082F04AtanRatio_exact : (q11EdgeS000G009082F04AtanReduced - (q11EdgeS000G009082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082F04AtanReduced * ((q11EdgeS000G009082F04AtanIndex : Rat) / 4)) = q11EdgeS000G009082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G009082F04AtanReduced = N3.frac (20857715025000000000) (8633288683372479345389) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8633288683372479345389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8633288683372479345389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((20857715025000000000 : Int) * 1 - (0 : Int) * 8633288683372479345389) * (8633288683372479345389 : Int) = (20857715025000000000 : Int) * 8633288683372479345389 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082F04AtanReduced - ((q11EdgeS000G009082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (20857715025000000000) (8633288683372479345389) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8633288683372479345389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20857715025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8633288683372479345389 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082F04AtanReduced * ((q11EdgeS000G009082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082F04AtanReduced * ((q11EdgeS000G009082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8633288683372479345389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8633288683372479345389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (20857715025000000000 : Int) * 1 * (8633288683372479345389 : Int) = (20857715025000000000 : Int) * 8633288683372479345389 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082F04AtanReduced - ((q11EdgeS000G009082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082F04AtanReduced * ((q11EdgeS000G009082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (20857715025000000000) (8633288683372479345389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082F04AtanRatio = N3.frac (20857715025000000000) (8633288683372479345389) := rfl
  have hInt35 : (8633288683372479345389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8633288683372479345389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (20857715025000000000 : Int) * 8633288683372479345389 = (20857715025000000000 : Int) * 8633288683372479345389 := rfl
  have hBridge38 : ((q11EdgeS000G009082F04AtanReduced - ((q11EdgeS000G009082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082F04AtanReduced * ((q11EdgeS000G009082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082F04AtanDown_exact : rdn q11EdgeS000G009082F04AtanRatio = q11EdgeS000G009082F04AtanDown := by
  have hBridge1 : q11EdgeS000G009082F04AtanRatio = N3.frac (20857715025000000000) (8633288683372479345389) := rfl
  have hInt2 : 0 < (8633288683372479345389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2656380556 : Int) * 8633288683372479345389 ≤ (20857715025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5980187895797052143716 rfl
  have hInt4 : (20857715025000000000 : Int) * 1099511627776 < ((2656380556 : Int)+1) * 8633288683372479345389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2653100787575427201672 rfl
  have hBridge5 : (rdn q11EdgeS000G009082F04AtanRatio) = N3.frac (2656380556) 1099511627776 := root129_rdn_cert (2656380556 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082F04AtanDown = N3.frac (664095139) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2656380556 : Int) * 274877906944 = (664095139 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082F04AtanRatio) = q11EdgeS000G009082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082F04AtanUp_exact : rup q11EdgeS000G009082F04AtanRatio = q11EdgeS000G009082F04AtanUp := by
  have hBridge1 : q11EdgeS000G009082F04AtanRatio = N3.frac (20857715025000000000) (8633288683372479345389) := rfl
  have hInt2 : 0 < (8633288683372479345389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2656380557 : Int)-1) * 8633288683372479345389 < (20857715025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5980187895797052143715 rfl
  have hInt4 : (20857715025000000000 : Int) * 1099511627776 ≤ (2656380557 : Int) * 8633288683372479345389 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653100787575427201673 rfl
  have hBridge5 : (rup q11EdgeS000G009082F04AtanRatio) = N3.frac (2656380557) 1099511627776 := root129_rup_cert (2656380557 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082F04AtanUp = N3.frac (2656380557) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2656380557 : Int) * 1099511627776 = (2656380557 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082F04AtanRatio) = q11EdgeS000G009082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082F04AtanH0 : Rat := ((8532980364931975964833595413913839860219726001072749120900574876108223089310219530534940551222085497205584134867787213 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G009082F04AtanH1 : Rat := ((37644293007565840307474476287308977630575725104182189455933650417730825393810794251454561717787 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G009082F04AtanH2 : Rat := ((298930642343713644307559570694905538430919839477410036186323199175971133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G009082F04AtanH3 : Rat := ((565187520475382614271637521532363312491520216175 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G009082F04AtanH4 : Rat := ((831132531783874766746607 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G009082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082F04AtanP1 : Rat := ((441022353643429321 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G009082F04AtanP2 : Rat := ((194500716413190035687225917122521041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G009082F04AtanP3 : Rat := ((85779163737878253670686766118154759021575460218843161 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G009082F04AtanP4 : Rat := ((37830528685244171741187991459385031368933309602943028521050599487723681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G009082F04AtanP5 : Rat := ((16684108800341652385852515151401867545371689112443890055404257861119713843470388901450601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G009082F04AtanP6 : Rat := ((7358064931569727536010694105686516703462872424804928590950550997077177430023154377161281780750449116471921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G009082F04AtanH6_exact : hsum (-q11EdgeS000G009082F04AtanDown ^ 2) 6 0 = q11EdgeS000G009082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G009082F04AtanDown = N3.frac (664095139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (664095139 : Int) * (664095139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (441022353643429321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F04AtanDown ^ 2) = (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) := pow_two q11EdgeS000G009082F04AtanDown
  have hBridge8 : (q11EdgeS000G009082F04AtanDown ^ 2) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F04AtanDown ^ 2)) = N3.frac (-441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082F04AtanH5_exact : hsum (-q11EdgeS000G009082F04AtanDown ^ 2) 5 1 = q11EdgeS000G009082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G009082F04AtanDown = N3.frac (664095139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (664095139 : Int) * (664095139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (441022353643429321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F04AtanDown ^ 2) = (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) := pow_two q11EdgeS000G009082F04AtanDown
  have hBridge8 : (q11EdgeS000G009082F04AtanDown ^ 2) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F04AtanDown ^ 2)) = N3.frac (-441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-441022353643429321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH6)) = q11EdgeS000G009082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F04AtanDown ^ 2) 5 0 q11EdgeS000G009082F04AtanH6 q11EdgeS000G009082F04AtanH5 q11EdgeS000G009082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c2ab53920d2b8196 : q11EdgeS000G009082F04AtanH4 = N3.frac (831132531783874766746607) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F04AtanH4_exact : hsum (-q11EdgeS000G009082F04AtanDown ^ 2) 4 2 = q11EdgeS000G009082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G009082F04AtanDown = N3.frac (664095139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (664095139 : Int) * (664095139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (441022353643429321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F04AtanDown ^ 2) = (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) := pow_two q11EdgeS000G009082F04AtanDown
  have hBridge8 : (q11EdgeS000G009082F04AtanDown ^ 2) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F04AtanDown ^ 2)) = N3.frac (-441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F04AtanH4 = N3.frac (831132531783874766746607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c2ab53920d2b8196
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-441022353643429321 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-441022353643429321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH5) = N3.frac (-441022353643429321) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-441022353643429321 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831132531783874766746607 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH5)) = N3.frac (831132531783874766746607) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831132531783874766746607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831132531783874766746607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH5)) = q11EdgeS000G009082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F04AtanDown ^ 2) 4 1 q11EdgeS000G009082F04AtanH5 q11EdgeS000G009082F04AtanH4 q11EdgeS000G009082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7278dcec81c1a508 : q11EdgeS000G009082F04AtanH3 = N3.frac (565187520475382614271637521532363312491520216175) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F04AtanH3_exact : hsum (-q11EdgeS000G009082F04AtanDown ^ 2) 3 3 = q11EdgeS000G009082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G009082F04AtanDown = N3.frac (664095139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (664095139 : Int) * (664095139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (441022353643429321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F04AtanDown ^ 2) = (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) := pow_two q11EdgeS000G009082F04AtanDown
  have hBridge8 : (q11EdgeS000G009082F04AtanDown ^ 2) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F04AtanDown ^ 2)) = N3.frac (-441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F04AtanH3 = N3.frac (565187520475382614271637521532363312491520216175) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7278dcec81c1a508
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F04AtanH4 = N3.frac (831132531783874766746607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c2ab53920d2b8196
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-441022353643429321 : Int) * (831132531783874766746607 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-366548025356946777674624233823073721063847 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH4) = N3.frac (-366548025356946777674624233823073721063847) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-366548025356946777674624233823073721063847 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565187520475382614271637521532363312491520216175 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH4)) = N3.frac (565187520475382614271637521532363312491520216175) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565187520475382614271637521532363312491520216175 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565187520475382614271637521532363312491520216175 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH4)) = q11EdgeS000G009082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F04AtanDown ^ 2) 3 2 q11EdgeS000G009082F04AtanH4 q11EdgeS000G009082F04AtanH3 q11EdgeS000G009082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9185508803a469a5 : q11EdgeS000G009082F04AtanH2 = N3.frac (298930642343713644307559570694905538430919839477410036186323199175971133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F04AtanH2_exact : hsum (-q11EdgeS000G009082F04AtanDown ^ 2) 2 4 = q11EdgeS000G009082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G009082F04AtanDown = N3.frac (664095139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (664095139 : Int) * (664095139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (441022353643429321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F04AtanDown ^ 2) = (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) := pow_two q11EdgeS000G009082F04AtanDown
  have hBridge8 : (q11EdgeS000G009082F04AtanDown ^ 2) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F04AtanDown ^ 2)) = N3.frac (-441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F04AtanH2 = N3.frac (298930642343713644307559570694905538430919839477410036186323199175971133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9185508803a469a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F04AtanH3 = N3.frac (565187520475382614271637521532363312491520216175) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7278dcec81c1a508
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-441022353643429321 : Int) * (565187520475382614271637521532363312491520216175 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-249260330529947141658517993625295673763575943966296830726253467175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH3) = N3.frac (-249260330529947141658517993625295673763575943966296830726253467175) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-249260330529947141658517993625295673763575943966296830726253467175 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298930642343713644307559570694905538430919839477410036186323199175971133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH3)) = N3.frac (298930642343713644307559570694905538430919839477410036186323199175971133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298930642343713644307559570694905538430919839477410036186323199175971133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298930642343713644307559570694905538430919839477410036186323199175971133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH3)) = q11EdgeS000G009082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F04AtanDown ^ 2) 2 3 q11EdgeS000G009082F04AtanH3 q11EdgeS000G009082F04AtanH2 q11EdgeS000G009082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f299cd353f5c842c : q11EdgeS000G009082F04AtanH1 = N3.frac (37644293007565840307474476287308977630575725104182189455933650417730825393810794251454561717787) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F04AtanH1_exact : hsum (-q11EdgeS000G009082F04AtanDown ^ 2) 1 5 = q11EdgeS000G009082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G009082F04AtanDown = N3.frac (664095139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (664095139 : Int) * (664095139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (441022353643429321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F04AtanDown ^ 2) = (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) := pow_two q11EdgeS000G009082F04AtanDown
  have hBridge8 : (q11EdgeS000G009082F04AtanDown ^ 2) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F04AtanDown ^ 2)) = N3.frac (-441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F04AtanH1 = N3.frac (37644293007565840307474476287308977630575725104182189455933650417730825393810794251454561717787) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f299cd353f5c842c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F04AtanH2 = N3.frac (298930642343713644307559570694905538430919839477410036186323199175971133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9185508803a469a5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-441022353643429321 : Int) * (298930642343713644307559570694905538430919839477410036186323199175971133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-131835095462566766400034496330785655410810764312455822225086338141025815668078814621790693 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH2) = N3.frac (-131835095462566766400034496330785655410810764312455822225086338141025815668078814621790693) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-131835095462566766400034496330785655410810764312455822225086338141025815668078814621790693 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37644293007565840307474476287308977630575725104182189455933650417730825393810794251454561717787 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH2)) = N3.frac (37644293007565840307474476287308977630575725104182189455933650417730825393810794251454561717787) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37644293007565840307474476287308977630575725104182189455933650417730825393810794251454561717787 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37644293007565840307474476287308977630575725104182189455933650417730825393810794251454561717787 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH2)) = q11EdgeS000G009082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F04AtanDown ^ 2) 1 4 q11EdgeS000G009082F04AtanH2 q11EdgeS000G009082F04AtanH1 q11EdgeS000G009082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ea0ea025c432579e : q11EdgeS000G009082F04AtanH0 = N3.frac (8532980364931975964833595413913839860219726001072749120900574876108223089310219530534940551222085497205584134867787213) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F04AtanH0_exact : hsum (-q11EdgeS000G009082F04AtanDown ^ 2) 0 6 = q11EdgeS000G009082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G009082F04AtanDown = N3.frac (664095139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (664095139 : Int) * (664095139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (441022353643429321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F04AtanDown ^ 2) = (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) := pow_two q11EdgeS000G009082F04AtanDown
  have hBridge8 : (q11EdgeS000G009082F04AtanDown ^ 2) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F04AtanDown ^ 2)) = N3.frac (-441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F04AtanH0 = N3.frac (8532980364931975964833595413913839860219726001072749120900574876108223089310219530534940551222085497205584134867787213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ea0ea025c432579e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F04AtanH1 = N3.frac (37644293007565840307474476287308977630575725104182189455933650417730825393810794251454561717787) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f299cd353f5c842c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-441022353643429321 : Int) * (37644293007565840307474476287308977630575725104182189455933650417730825393810794251454561717787 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-16601974703439575584207773511504442855034687424173126977414248741031829645142499461484601429046256601239283032627 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH1) = N3.frac (-16601974703439575584207773511504442855034687424173126977414248741031829645142499461484601429046256601239283032627) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-16601974703439575584207773511504442855034687424173126977414248741031829645142499461484601429046256601239283032627 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532980364931975964833595413913839860219726001072749120900574876108223089310219530534940551222085497205584134867787213 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH1)) = N3.frac (8532980364931975964833595413913839860219726001072749120900574876108223089310219530534940551222085497205584134867787213) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532980364931975964833595413913839860219726001072749120900574876108223089310219530534940551222085497205584134867787213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532980364931975964833595413913839860219726001072749120900574876108223089310219530534940551222085497205584134867787213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082F04AtanDown ^ 2)) * q11EdgeS000G009082F04AtanH1)) = q11EdgeS000G009082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F04AtanDown ^ 2) 0 5 q11EdgeS000G009082F04AtanH1 q11EdgeS000G009082F04AtanH0 q11EdgeS000G009082F04AtanH1_exact hBridge33
theorem q11EdgeS000G009082F04AtanP0_exact : (q11EdgeS000G009082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G009082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_98c25519d0cebe45 : q11EdgeS000G009082F04AtanP1 = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F04AtanP1_exact : (q11EdgeS000G009082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G009082F04AtanP1 = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_98c25519d0cebe45
  have hBridge2 : q11EdgeS000G009082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082F04AtanDown = N3.frac (664095139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (664095139 : Int) * (664095139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (441022353643429321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F04AtanDown ^ 2) = (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) := pow_two q11EdgeS000G009082F04AtanDown
  have hBridge10 : (q11EdgeS000G009082F04AtanDown ^ 2) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (441022353643429321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (441022353643429321 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F04AtanP0 * (q11EdgeS000G009082F04AtanDown ^ 2)) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (441022353643429321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (441022353643429321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F04AtanP0 * (q11EdgeS000G009082F04AtanDown ^ 2)) = q11EdgeS000G009082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F04AtanDown ^ 2) 0 q11EdgeS000G009082F04AtanP0 q11EdgeS000G009082F04AtanP1 q11EdgeS000G009082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3f32065efb7d1146 : q11EdgeS000G009082F04AtanP2 = N3.frac (194500716413190035687225917122521041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F04AtanP2_exact : (q11EdgeS000G009082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G009082F04AtanP2 = N3.frac (194500716413190035687225917122521041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3f32065efb7d1146
  have hBridge2 : q11EdgeS000G009082F04AtanP1 = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_98c25519d0cebe45
  have hBridge3 : q11EdgeS000G009082F04AtanDown = N3.frac (664095139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (664095139 : Int) * (664095139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (441022353643429321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F04AtanDown ^ 2) = (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) := pow_two q11EdgeS000G009082F04AtanDown
  have hBridge10 : (q11EdgeS000G009082F04AtanDown ^ 2) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (441022353643429321 : Int) * (441022353643429321 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (194500716413190035687225917122521041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F04AtanP1 * (q11EdgeS000G009082F04AtanDown ^ 2)) = N3.frac (194500716413190035687225917122521041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194500716413190035687225917122521041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (194500716413190035687225917122521041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F04AtanP1 * (q11EdgeS000G009082F04AtanDown ^ 2)) = q11EdgeS000G009082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F04AtanDown ^ 2) 1 q11EdgeS000G009082F04AtanP1 q11EdgeS000G009082F04AtanP2 q11EdgeS000G009082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6dd87703d5337136 : q11EdgeS000G009082F04AtanP3 = N3.frac (85779163737878253670686766118154759021575460218843161) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F04AtanP3_exact : (q11EdgeS000G009082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G009082F04AtanP3 = N3.frac (85779163737878253670686766118154759021575460218843161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6dd87703d5337136
  have hBridge2 : q11EdgeS000G009082F04AtanP2 = N3.frac (194500716413190035687225917122521041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3f32065efb7d1146
  have hBridge3 : q11EdgeS000G009082F04AtanDown = N3.frac (664095139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (664095139 : Int) * (664095139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (441022353643429321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F04AtanDown ^ 2) = (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) := pow_two q11EdgeS000G009082F04AtanDown
  have hBridge10 : (q11EdgeS000G009082F04AtanDown ^ 2) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194500716413190035687225917122521041 : Int) * (441022353643429321 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (85779163737878253670686766118154759021575460218843161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F04AtanP2 * (q11EdgeS000G009082F04AtanDown ^ 2)) = N3.frac (85779163737878253670686766118154759021575460218843161) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85779163737878253670686766118154759021575460218843161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (85779163737878253670686766118154759021575460218843161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F04AtanP2 * (q11EdgeS000G009082F04AtanDown ^ 2)) = q11EdgeS000G009082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F04AtanDown ^ 2) 2 q11EdgeS000G009082F04AtanP2 q11EdgeS000G009082F04AtanP3 q11EdgeS000G009082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b3e1b015bb76c4cf : q11EdgeS000G009082F04AtanP4 = N3.frac (37830528685244171741187991459385031368933309602943028521050599487723681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F04AtanP4_exact : (q11EdgeS000G009082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G009082F04AtanP4 = N3.frac (37830528685244171741187991459385031368933309602943028521050599487723681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b3e1b015bb76c4cf
  have hBridge2 : q11EdgeS000G009082F04AtanP3 = N3.frac (85779163737878253670686766118154759021575460218843161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6dd87703d5337136
  have hBridge3 : q11EdgeS000G009082F04AtanDown = N3.frac (664095139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (664095139 : Int) * (664095139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (441022353643429321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F04AtanDown ^ 2) = (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) := pow_two q11EdgeS000G009082F04AtanDown
  have hBridge10 : (q11EdgeS000G009082F04AtanDown ^ 2) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85779163737878253670686766118154759021575460218843161 : Int) * (441022353643429321 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (37830528685244171741187991459385031368933309602943028521050599487723681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F04AtanP3 * (q11EdgeS000G009082F04AtanDown ^ 2)) = N3.frac (37830528685244171741187991459385031368933309602943028521050599487723681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37830528685244171741187991459385031368933309602943028521050599487723681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (37830528685244171741187991459385031368933309602943028521050599487723681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F04AtanP3 * (q11EdgeS000G009082F04AtanDown ^ 2)) = q11EdgeS000G009082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F04AtanDown ^ 2) 3 q11EdgeS000G009082F04AtanP3 q11EdgeS000G009082F04AtanP4 q11EdgeS000G009082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9d6563451cd45a89 : q11EdgeS000G009082F04AtanP5 = N3.frac (16684108800341652385852515151401867545371689112443890055404257861119713843470388901450601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F04AtanP5_exact : (q11EdgeS000G009082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G009082F04AtanP5 = N3.frac (16684108800341652385852515151401867545371689112443890055404257861119713843470388901450601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9d6563451cd45a89
  have hBridge2 : q11EdgeS000G009082F04AtanP4 = N3.frac (37830528685244171741187991459385031368933309602943028521050599487723681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b3e1b015bb76c4cf
  have hBridge3 : q11EdgeS000G009082F04AtanDown = N3.frac (664095139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (664095139 : Int) * (664095139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (441022353643429321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F04AtanDown ^ 2) = (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) := pow_two q11EdgeS000G009082F04AtanDown
  have hBridge10 : (q11EdgeS000G009082F04AtanDown ^ 2) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37830528685244171741187991459385031368933309602943028521050599487723681 : Int) * (441022353643429321 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (16684108800341652385852515151401867545371689112443890055404257861119713843470388901450601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F04AtanP4 * (q11EdgeS000G009082F04AtanDown ^ 2)) = N3.frac (16684108800341652385852515151401867545371689112443890055404257861119713843470388901450601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16684108800341652385852515151401867545371689112443890055404257861119713843470388901450601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (16684108800341652385852515151401867545371689112443890055404257861119713843470388901450601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F04AtanP4 * (q11EdgeS000G009082F04AtanDown ^ 2)) = q11EdgeS000G009082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F04AtanDown ^ 2) 4 q11EdgeS000G009082F04AtanP4 q11EdgeS000G009082F04AtanP5 q11EdgeS000G009082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7595d862344b403b : q11EdgeS000G009082F04AtanP6 = N3.frac (7358064931569727536010694105686516703462872424804928590950550997077177430023154377161281780750449116471921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F04AtanP6_exact : (q11EdgeS000G009082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G009082F04AtanP6 = N3.frac (7358064931569727536010694105686516703462872424804928590950550997077177430023154377161281780750449116471921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7595d862344b403b
  have hBridge2 : q11EdgeS000G009082F04AtanP5 = N3.frac (16684108800341652385852515151401867545371689112443890055404257861119713843470388901450601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9d6563451cd45a89
  have hBridge3 : q11EdgeS000G009082F04AtanDown = N3.frac (664095139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (664095139 : Int) * (664095139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (441022353643429321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F04AtanDown ^ 2) = (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanDown) := pow_two q11EdgeS000G009082F04AtanDown
  have hBridge10 : (q11EdgeS000G009082F04AtanDown ^ 2) = N3.frac (441022353643429321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16684108800341652385852515151401867545371689112443890055404257861119713843470388901450601 : Int) * (441022353643429321 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (7358064931569727536010694105686516703462872424804928590950550997077177430023154377161281780750449116471921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F04AtanP5 * (q11EdgeS000G009082F04AtanDown ^ 2)) = N3.frac (7358064931569727536010694105686516703462872424804928590950550997077177430023154377161281780750449116471921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7358064931569727536010694105686516703462872424804928590950550997077177430023154377161281780750449116471921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (7358064931569727536010694105686516703462872424804928590950550997077177430023154377161281780750449116471921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F04AtanP5 * (q11EdgeS000G009082F04AtanDown ^ 2)) = q11EdgeS000G009082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F04AtanDown ^ 2) 5 q11EdgeS000G009082F04AtanP5 q11EdgeS000G009082F04AtanP6 q11EdgeS000G009082F04AtanP5_exact hBridge19
def q11EdgeS000G009082F04AtanSeries : QI := ⟨((5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341 : Rat) / (45045 * 2 ^ 494)), ((5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G009082F04AtanShifted : QI := ⟨((5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341 : Rat) / (45045 * 2 ^ 494)), ((5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G009082F04AtanPositive : QI := ⟨((68920104762826697933220233043449525485102363156875452603003770816214871376650768398233034468424528022160613142697226398937232574783983023020609320647149925659551977313 : Rat) / (859165191650390625 * 2 ^ 494)), ((68920104762866664303478885560050470521379090250144287254996278636331826494958607824911906812742103535600428753898312305936376175076007399874230895700224237169410322591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G009082F04AtanValue : QI := ⟨((862226225395 : Rat) / 549755813888), ((215556556349 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_0937470ca20dde7c : q11EdgeS000G009082F04AtanSeries.lo = N3.frac (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dbc952fa6566ccfb : q11EdgeS000G009082F04AtanSeries.hi = N3.frac (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F04AtanSeries_exact : atser q11EdgeS000G009082F04AtanRatio = q11EdgeS000G009082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082F04AtanRatio q11EdgeS000G009082F04AtanDown q11EdgeS000G009082F04AtanUp q11EdgeS000G009082F04AtanH0 q11EdgeS000G009082F04AtanP6 q11EdgeS000G009082F04AtanSeries
    q11EdgeS000G009082F04AtanDown_exact q11EdgeS000G009082F04AtanUp_exact q11EdgeS000G009082F04AtanH0_exact q11EdgeS000G009082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F04AtanDown = N3.frac (664095139) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G009082F04AtanUp = N3.frac (2656380557) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082F04AtanH0 = N3.frac (8532980364931975964833595413913839860219726001072749120900574876108223089310219530534940551222085497205584134867787213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ea0ea025c432579e
  have hBridge7 : q11EdgeS000G009082F04AtanP6 = N3.frac (7358064931569727536010694105686516703462872424804928590950550997077177430023154377161281780750449116471921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7595d862344b403b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (664095139 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 664095139 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (664095139 : Int) * (8532980364931975964833595413913839860219726001072749120900574876108223089310219530534940551222085497205584134867787213 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (5666710781533771303910825658272874015996359509224321476556595077528998191538479653251116089720567488136626507621217895839657607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanH0) = N3.frac (5666710781533771303910825658272874015996359509224321476556595077528998191538479653251116089720567488136626507621217895839657607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (664095139 : Int) * (7358064931569727536010694105686516703462872424804928590950550997077177430023154377161281780750449116471921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4886455153501823696219149407602368000611998044290096100492380306530556739118889479319379849605637030315847566092019 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanP6) = N3.frac (4886455153501823696219149407602368000611998044290096100492380306530556739118889479319379849605637030315847566092019) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4886455153501823696219149407602368000611998044290096100492380306530556739118889479319379849605637030315847566092019 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4886455153501823696219149407602368000611998044290096100492380306530556739118889479319379849605637030315847566092019 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanP6) / (13 : Rat)) = N3.frac (4886455153501823696219149407602368000611998044290096100492380306530556739118889479319379849605637030315847566092019) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((5666710781533771303910825658272874015996359509224321476556595077528998191538479653251116089720567488136626507621217895839657607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4886455153501823696219149407602368000611998044290096100492380306530556739118889479319379849605637030315847566092019 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanH0) - ((q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanP6) / (13 : Rat))) = N3.frac (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((5666710781533771303910825658272874015996359509224321476556595077528998191538479653251116089720567488136626507621217895839657607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4886455153501823696219149407602368000611998044290096100492380306530556739118889479319379849605637030315847566092019 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (5566139293068875885562074722935192522604929185674369631703633683805879443797945631898209184772894245257205018436391518709663059707622557673941801824011 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanH0) + ((q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanP6) / (13 : Rat))) = N3.frac (5566139293068875885562074722935192522604929185674369631703633683805879443797945631898209184772894245257205018436391518709663059707622557673941801824011) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2656380557 : Int) * 274877906944 - (664095139 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G009082F04AtanUp - q11EdgeS000G009082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5566139293068875885562074722935192522604929185674369631703633683805879443797945631898209184772894245257205018436391518709663059707622557673941801824011 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanH0) + ((q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G009082F04AtanUp - q11EdgeS000G009082F04AtanDown)) = N3.frac (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082F04AtanSeries.lo = N3.frac (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0937470ca20dde7c
  have hBridge52 : q11EdgeS000G009082F04AtanSeries.hi = N3.frac (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dbc952fa6566ccfb
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanH0) - ((q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanP6) / (13 : Rat))) = q11EdgeS000G009082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanH0) + ((q11EdgeS000G009082F04AtanDown * q11EdgeS000G009082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G009082F04AtanUp - q11EdgeS000G009082F04AtanDown)) = q11EdgeS000G009082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e69cd5f60d0375c6 : q11EdgeS000G009082F04AtanShifted.lo = N3.frac (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d91d26b9e204fb75 : q11EdgeS000G009082F04AtanShifted.hi = N3.frac (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F04AtanShifted_exact : atanS q11EdgeS000G009082F04AtanReduced = q11EdgeS000G009082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082F04AtanReduced q11EdgeS000G009082F04AtanRatio q11EdgeS000G009082F04AtanIndex q11EdgeS000G009082F04AtanSeries q11EdgeS000G009082F04AtanShifted
    q11EdgeS000G009082F04AtanIndex_exact q11EdgeS000G009082F04AtanRatio_exact q11EdgeS000G009082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F04AtanSeries.lo = N3.frac (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0937470ca20dde7c
  have hBridge5 : q11EdgeS000G009082F04AtanSeries.hi = N3.frac (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dbc952fa6566ccfb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082F04AtanSeries.lo) = N3.frac (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082F04AtanSeries.hi) = N3.frac (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082F04AtanShifted.lo = N3.frac (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e69cd5f60d0375c6
  have hBridge17 : q11EdgeS000G009082F04AtanShifted.hi = N3.frac (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d91d26b9e204fb75
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082F04AtanSeries.lo) = q11EdgeS000G009082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082F04AtanSeries.hi) = q11EdgeS000G009082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_88654ae29bbb1211 : q11EdgeS000G009082F04AtanPositive.lo = N3.frac (68920104762826697933220233043449525485102363156875452603003770816214871376650768398233034468424528022160613142697226398937232574783983023020609320647149925659551977313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ed2d090c8eef067 : q11EdgeS000G009082F04AtanPositive.hi = N3.frac (68920104762866664303478885560050470521379090250144287254996278636331826494958607824911906812742103535600428753898312305936376175076007399874230895700224237169410322591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F04AtanPositive_exact : atanP q11EdgeS000G009082F04AtanMagnitude = q11EdgeS000G009082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082F04AtanMagnitude q11EdgeS000G009082F04AtanReduced q11EdgeS000G009082F04AtanShifted q11EdgeS000G009082F04AtanPositive
    q11EdgeS000G009082F04AtanReduced_exact q11EdgeS000G009082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F04AtanMagnitude = N3.frac (8633288683372479345389) (20857715025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt7 : (1 : Int) * 20857715025000000000 < (8633288683372479345389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8612430968347479345388 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082F04AtanShifted.lo = N3.frac (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e69cd5f60d0375c6
  have hBridge24 : q11EdgeS000G009082F04AtanShifted.hi = N3.frac (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d91d26b9e204fb75
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (5566139295164264707059393915562027141889099697671795237601889173430181909211827022814561789971503901538899726320202576997935698748650790017042421313291 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68920104762826697933220233043449525485102363156875452603003770816214871376650768398233034468424528022160613142697226398937232574783983023020609320647149925659551977313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082F04AtanShifted.hi) = N3.frac (68920104762826697933220233043449525485102363156875452603003770816214871376650768398233034468424528022160613142697226398937232574783983023020609320647149925659551977313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (5566139293068875885562074722935158659470715418036154832998238999395635202651498701532232772577369988499002924532299835407305292643002468850308784132341 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68920104762866664303478885560050470521379090250144287254996278636331826494958607824911906812742103535600428753898312305936376175076007399874230895700224237169410322591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082F04AtanShifted.lo) = N3.frac (68920104762866664303478885560050470521379090250144287254996278636331826494958607824911906812742103535600428753898312305936376175076007399874230895700224237169410322591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082F04AtanPositive.lo = N3.frac (68920104762826697933220233043449525485102363156875452603003770816214871376650768398233034468424528022160613142697226398937232574783983023020609320647149925659551977313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88654ae29bbb1211
  have hBridge46 : q11EdgeS000G009082F04AtanPositive.hi = N3.frac (68920104762866664303478885560050470521379090250144287254996278636331826494958607824911906812742103535600428753898312305936376175076007399874230895700224237169410322591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ed2d090c8eef067
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68920104762826697933220233043449525485102363156875452603003770816214871376650768398233034468424528022160613142697226398937232574783983023020609320647149925659551977313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68920104762826697933220233043449525485102363156875452603003770816214871376650768398233034468424528022160613142697226398937232574783983023020609320647149925659551977313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082F04AtanShifted.hi) = q11EdgeS000G009082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68920104762866664303478885560050470521379090250144287254996278636331826494958607824911906812742103535600428753898312305936376175076007399874230895700224237169410322591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68920104762866664303478885560050470521379090250144287254996278636331826494958607824911906812742103535600428753898312305936376175076007399874230895700224237169410322591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082F04AtanShifted.lo) = q11EdgeS000G009082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082F04AtanValue_exact : atanI q11EdgeS000G009082F04AtanArgument = q11EdgeS000G009082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082F04AtanArgument q11EdgeS000G009082F04AtanMagnitude q11EdgeS000G009082F04AtanPositive q11EdgeS000G009082F04AtanValue
    q11EdgeS000G009082F04AtanMagnitude_exact q11EdgeS000G009082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F04AtanArgument = N3.frac (8633288683372479345389) (20857715025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt7 : (0 : Int) * 20857715025000000000 ≤ (8633288683372479345389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633288683372479345389 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082F04AtanPositive.lo = N3.frac (68920104762826697933220233043449525485102363156875452603003770816214871376650768398233034468424528022160613142697226398937232574783983023020609320647149925659551977313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88654ae29bbb1211
  have hBridge10 : q11EdgeS000G009082F04AtanPositive.hi = N3.frac (68920104762866664303478885560050470521379090250144287254996278636331826494958607824911906812742103535600428753898312305936376175076007399874230895700224237169410322591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ed2d090c8eef067
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1724452450790 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68920104762826697933220233043449525485102363156875452603003770816214871376650768398233034468424528022160613142697226398937232574783983023020609320647149925659551977313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5588101857917472212035502334281634907304670562390828215629715709771378059879929612503605962462782928014251699170623434377536554649000457044629073051384978296052645888 rfl
  have hInt13 : (68920104762826697933220233043449525485102363156875452603003770816214871376650768398233034468424528022160613142697226398937232574783983023020609320647149925659551977313 : Int) * 1099511627776 < ((1724452450790 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38355386719889987182522012420728732668459580480216554750136135929705143807350177374471140416441903272265249585943051980724167840498981046587196232548615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G009082F04AtanPositive.lo) = N3.frac (1724452450790) 1099511627776 := root129_rdn_cert (1724452450790 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1724452450792 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68920104762866664303478885560050470521379090250144287254996278636331826494958607824911906812742103535600428753898312305936376175076007399874230895700224237169410322591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5588102099499355493741927035802844037277780502660200303066584897682042881967355554255456251568724408737054477498679414332663704098534220731493608746226466087675887615 rfl
  have hInt17 : (68920104762866664303478885560050470521379090250144287254996278636331826494958607824911906812742103535600428753898312305936376175076007399874230895700224237169410322591 : Int) * 1099511627776 ≤ (1724452450792 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38355386478308103900815587719207523538486470539947182662699266741794478985262751432719290127335961791542446807614996000769040691049447282900331696853773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G009082F04AtanPositive.hi) = N3.frac (1724452450792) 1099511627776 := root129_rup_cert (1724452450792 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082F04AtanValue.lo = N3.frac (862226225395) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G009082F04AtanValue.hi = N3.frac (215556556349) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724452450790 : Int) * 549755813888 = (862226225395 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082F04AtanPositive.lo) = q11EdgeS000G009082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724452450792 : Int) * 137438953472 = (215556556349 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082F04AtanPositive.hi) = q11EdgeS000G009082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082F04 : EV := ⟨⟨((7109210387405 : Rat) / 1099511627776), ((7109210387627 : Rat) / 1099511627776)⟩, ⟨((4249462430787 : Rat) / 2199023255552), ((4249462430851 : Rat) / 2199023255552)⟩, ⟨((862226225395 : Rat) / 549755813888), ((215556556349 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G009082F04AtU_exact : edge q11EdgeS000G009082F04U q11EdgeS000G009082Y = q11EdgeS000G009082F04 := by
  refine q11Edge082_exact q11EdgeS000G009082F04U q11EdgeS000G009082Y q11EdgeS000G009082F04LogArgument q11EdgeS000G009082F04AtanArgument q11EdgeS000G009082F04LogValue q11EdgeS000G009082F04AtanValue q11EdgeS000G009082F04
    q11EdgeS000G009082F04LogArgument_exact q11EdgeS000G009082F04AtanArgument_exact q11EdgeS000G009082F04LogValue_exact q11EdgeS000G009082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F04U = N3.frac (8633288683372479345389) (1250066367045031805000) := rfl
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
  have hInt18 : (0 : Int) * 1250066367045031805000 ≤ (8633288683372479345389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633288683372479345389 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082F04LogValue.lo = N3.frac (4249462430787) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G009082F04LogValue.hi = N3.frac (4249462430851) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249462430787 : Int) * (2199023255552 : Int) = (4249462430787 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F04LogValue.lo) = N3.frac (4249462430787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249462430851 : Int) * (2199023255552 : Int) = (4249462430851 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F04LogValue.hi) = N3.frac (4249462430851) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082F04AtanValue.lo = N3.frac (862226225395) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G009082F04AtanValue.hi = N3.frac (215556556349) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249462430787 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050439175235 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050439175235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (549785002423085441203696566272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8633288683372479345389 : Int) * (2050439175235 : Int) * (549785002423085441203696566272000 : Int) = (3540406665499985121451298772048283 : Int) * 1250066367045031805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F04LogValue.lo) - (1 : Rat))) = N3.frac (3540406665499985121451298772048283) (549785002423085441203696566272000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147597665715177504701939712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (862226225395 : Int) * (2147597665715177504701939712 : Int) = (56200215301157275187109375 : Int) * 250013273409006361 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082F04AtanValue.lo) = N3.frac (56200215301157275187109375) (2147597665715177504701939712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (549785002423085441203696566272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147597665715177504701939712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (549785002423085441203696566272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3540406665499985121451298772048283 : Int) * 2147597665715177504701939712 + (56200215301157275187109375 : Int) * 549785002423085441203696566272000) * (549785002423085441203696566272000 : Int) = (3554793920617081383899198772048283 : Int) * 549785002423085441203696566272000 * 2147597665715177504701939712 := rfl
  have hBridge57 : ((q11EdgeS000G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F04AtanValue.lo)) = N3.frac (3554793920617081383899198772048283) (549785002423085441203696566272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249462430851 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050439175299 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050439175299) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8633288683372479345389 : Int) * (2050439175299 : Int) * (2748925012115427206018482831360000 : Int) = (17702033328052456082992332538346311 : Int) * 1250066367045031805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F04LogValue.hi) - (1 : Rat))) = N3.frac (17702033328052456082992332538346311) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536899416428794376175484928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (215556556349 : Int) * (536899416428794376175484928 : Int) = (14050053825305613886640625 : Int) * 250013273409006361 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082F04AtanValue.hi) = N3.frac (14050053825305613886640625) (536899416428794376175484928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536899416428794376175484928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17702033328052456082992332538346311 : Int) * 536899416428794376175484928 + (14050053825305613886640625 : Int) * 2748925012115427206018482831360000) * (2748925012115427206018482831360000 : Int) = (17773969603638020826091932538346311 : Int) * 2748925012115427206018482831360000 * 536899416428794376175484928 := rfl
  have hBridge77 : ((q11EdgeS000G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F04AtanValue.hi)) = N3.frac (17773969603638020826091932538346311) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (549785002423085441203696566272000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7109210387405 : Int) * 549785002423085441203696566272000 ≤ (3554793920617081383899198772048283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233965626127784332354634391748608 rfl
  have hInt80 : (3554793920617081383899198772048283 : Int) * 1099511627776 < ((7109210387405 : Int)+1) * 549785002423085441203696566272000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315819376295301108849062174523391 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F04AtanValue.lo))) = N3.frac (7109210387405) 1099511627776 := root129_rdn_cert (7109210387405 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748925012115427206018482831360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7109210387627 : Int)-1) * 2748925012115427206018482831360000 < (17773969603638020826091932538346311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1262816426084468205480358063374335 rfl
  have hInt84 : (17773969603638020826091932538346311 : Int) * 1099511627776 ≤ (7109210387627 : Int) * 2748925012115427206018482831360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1486108586030959000538124767985664 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F04AtanValue.hi))) = N3.frac (7109210387627) 1099511627776 := root129_rup_cert (7109210387627 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082F04.g.lo = N3.frac (7109210387405) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7109210387405 : Int) * 1099511627776 = (7109210387405 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F04AtanValue.lo))) = q11EdgeS000G009082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082F04.g.hi = N3.frac (7109210387627) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7109210387627 : Int) * 1099511627776 = (7109210387627 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F04AtanValue.hi))) = q11EdgeS000G009082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082F04.l.lo = N3.frac (4249462430787) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249462430787 : Int) * 2199023255552 = (4249462430787 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F04LogValue.lo) = q11EdgeS000G009082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082F04.l.hi = N3.frac (4249462430851) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249462430851 : Int) * 2199023255552 = (4249462430851 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F04LogValue.hi) = q11EdgeS000G009082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082F04.a.lo = N3.frac (862226225395) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (862226225395 : Int) * 549755813888 = (862226225395 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G009082F04AtanValue.lo = q11EdgeS000G009082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082F04.a.hi = N3.frac (215556556349) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (215556556349 : Int) * 137438953472 = (215556556349 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G009082F04AtanValue.hi = q11EdgeS000G009082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082F04_exact : edge (q11EdgeS000G009082X + frequencyEdge 4) q11EdgeS000G009082Y = q11EdgeS000G009082F04 := by
  rw [q11EdgeS000G009082F04U_exact]
  exact q11EdgeS000G009082F04AtU_exact

end Li2Lean.P0.Q11Data
end
