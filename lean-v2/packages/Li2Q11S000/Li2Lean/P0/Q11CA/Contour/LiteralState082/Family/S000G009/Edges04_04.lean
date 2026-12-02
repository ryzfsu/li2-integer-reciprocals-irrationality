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
def q11EdgeS000G009082P04U : Rat := ((2070440256386062369139 : Rat) / 1250066367045031805000)
def q11EdgeS000G009082P04LogArgument : Rat := ((4287157899540047787683904472033217499601321 : Rat) / 1562665922017164178753632733461558025000000)
def q11EdgeS000G009082P04AtanArgument : Rat := ((9041223827013372791 : Rat) / 91081725000000000)
theorem q11EdgeS000G009082P04U_exact : q11EdgeS000G009082X - pinnedEdge 4 = q11EdgeS000G009082P04U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007990031669836222889 : Int) * 32 - (24 : Int) * 1250066367045031805000) * (1250066367045031805000 : Int) = (2070440256386062369139 : Int) * 1250066367045031805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G009082X - pinnedEdge 4) = N3.frac (2070440256386062369139) (1250066367045031805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082P04U = N3.frac (2070440256386062369139) (1250066367045031805000) := rfl
  have hInt9 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2070440256386062369139 : Int) * 1250066367045031805000 = (2070440256386062369139 : Int) * 1250066367045031805000 := rfl
  have hBridge12 : (q11EdgeS000G009082X - pinnedEdge 4) = q11EdgeS000G009082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G009082P04LogArgument_exact : q11EdgeS000G009082P04U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082P04LogArgument := by
  have hBridge1 : q11EdgeS000G009082P04U = N3.frac (2070440256386062369139) (1250066367045031805000) := rfl
  have hInt2 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070440256386062369139 : Int) * (2070440256386062369139 : Int) * (1562665922017164178753632733461558025000000 : Int) = (4286722855263983676933279472033217499601321 : Int) * 1250066367045031805000 * 1250066367045031805000 := rfl
  have hBridge6 : (q11EdgeS000G009082P04U * q11EdgeS000G009082P04U) = N3.frac (4286722855263983676933279472033217499601321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P04U ^ 2) = (q11EdgeS000G009082P04U * q11EdgeS000G009082P04U) := pow_two q11EdgeS000G009082P04U
  have hBridge8 : (q11EdgeS000G009082P04U ^ 2) = N3.frac (4286722855263983676933279472033217499601321) (1562665922017164178753632733461558025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4286722855263983676933279472033217499601321 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 1562665922017164178753632733461558025000000) * (1562665922017164178753632733461558025000000 : Int) = (4287157899540047787683904472033217499601321 : Int) * 1562665922017164178753632733461558025000000 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082P04U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (4287157899540047787683904472033217499601321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082P04LogArgument = N3.frac (4287157899540047787683904472033217499601321) (1562665922017164178753632733461558025000000) := rfl
  have hInt23 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4287157899540047787683904472033217499601321 : Int) * 1562665922017164178753632733461558025000000 = (4287157899540047787683904472033217499601321 : Int) * 1562665922017164178753632733461558025000000 := rfl
  have hBridge26 : ((q11EdgeS000G009082P04U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082P04AtanArgument_exact : q11EdgeS000G009082P04U / q11EdgeS000G009082Y = q11EdgeS000G009082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G009082P04U = N3.frac (2070440256386062369139) (1250066367045031805000) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91081725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2070440256386062369139 : Int) * 250013273409006361 * (91081725000000000 : Int) = (9041223827013372791 : Int) * 1250066367045031805000 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082P04U / q11EdgeS000G009082Y) = N3.frac (9041223827013372791) (91081725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082P04AtanArgument = N3.frac (9041223827013372791) (91081725000000000) := rfl
  have hInt10 : (91081725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (91081725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9041223827013372791 : Int) * 91081725000000000 = (9041223827013372791 : Int) * 91081725000000000 := rfl
  have hBridge13 : (q11EdgeS000G009082P04U / q11EdgeS000G009082Y) = q11EdgeS000G009082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082P04LogK : Int := 2
def q11EdgeS000G009082P04LogDown : Rat := ((754124713133 : Rat) / 1099511627776)
def q11EdgeS000G009082P04LogUp : Rat := ((377062356567 : Rat) / 549755813888)
def q11EdgeS000G009082P04LogY : Rat := ((-345386914643 : Rat) / 1853636340909)
theorem q11EdgeS000G009082P04LogK_exact : logRed q11EdgeS000G009082P04LogArgument = q11EdgeS000G009082P04LogK := by
  have hBridge1 : q11EdgeS000G009082P04LogArgument = N3.frac (4287157899540047787683904472033217499601321) (1562665922017164178753632733461558025000000) := rfl
  have hInt2 : (1562665922017164178753632733461558025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (22512974315656123661529436025275384733081 : Int) * 4287157899540047787683904472033217499601321 + (-61764113698031498768761572952428077344300 : Int) * 1562665922017164178753632733461558025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082P04LogArgument.num = (4287157899540047787683904472033217499601321 : Int) ∧ q11EdgeS000G009082P04LogArgument.den = (1562665922017164178753632733461558025000000 : Nat) := N3.canonical hInt2 (22512974315656123661529436025275384733081) (-61764113698031498768761572952428077344300) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4287157899540047787683904472033217499601321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4287157899540047787683904472033217499601321 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4287157899540047787683904472033217499601321 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562665922017164178753632733461558025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562665922017164178753632733461558025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562665922017164178753632733461558025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125331844034328357507265466923116050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4287157899540047787683904472033217499601321 : Int) * 1 * (3125331844034328357507265466923116050000000 : Int) = (4287157899540047787683904472033217499601321 : Int) * 1562665922017164178753632733461558025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G009082P04LogArgument / pow2z (1 : Int)) = N3.frac (4287157899540047787683904472033217499601321) (3125331844034328357507265466923116050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3125331844034328357507265466923116050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125331844034328357507265466923116049999999 rfl
  have hInt41 : (4 : Int) * 3125331844034328357507265466923116050000000 < (4287157899540047787683904472033217499601321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360146322482829933022651548407188298803962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G009082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G009082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4287157899540047787683904472033217499601321 : Int) - (Nat.log2 1562665922017164178753632733461558025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G009082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G009082P04LogDown_exact : rdn (q11EdgeS000G009082P04LogArgument / pow2z q11EdgeS000G009082P04LogK) = q11EdgeS000G009082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G009082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P04LogArgument = N3.frac (4287157899540047787683904472033217499601321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250663688068656715014530933846232100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4287157899540047787683904472033217499601321 : Int) * 1 * (6250663688068656715014530933846232100000000 : Int) = (4287157899540047787683904472033217499601321 : Int) * 1562665922017164178753632733461558025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P04LogArgument / pow2z q11EdgeS000G009082P04LogK) = N3.frac (4287157899540047787683904472033217499601321) (6250663688068656715014530933846232100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250663688068656715014530933846232100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754124713133 : Int) * 6250663688068656715014530933846232100000000 ≤ (4287157899540047787683904472033217499601321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379484718170176587184458583860914449892096 rfl
  have hInt18 : (4287157899540047787683904472033217499601321 : Int) * 1099511627776 < ((754124713133 : Int)+1) * 6250663688068656715014530933846232100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5871178969898480127830072349985317650107903 rfl
  have hBridge19 : (rdn (q11EdgeS000G009082P04LogArgument / pow2z q11EdgeS000G009082P04LogK)) = N3.frac (754124713133) 1099511627776 := root129_rdn_cert (754124713133 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P04LogDown = N3.frac (754124713133) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754124713133 : Int) * 1099511627776 = (754124713133 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G009082P04LogArgument / pow2z q11EdgeS000G009082P04LogK)) = q11EdgeS000G009082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P04LogUp_exact : rup (q11EdgeS000G009082P04LogArgument / pow2z q11EdgeS000G009082P04LogK) = q11EdgeS000G009082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G009082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P04LogArgument = N3.frac (4287157899540047787683904472033217499601321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250663688068656715014530933846232100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4287157899540047787683904472033217499601321 : Int) * 1 * (6250663688068656715014530933846232100000000 : Int) = (4287157899540047787683904472033217499601321 : Int) * 1562665922017164178753632733461558025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P04LogArgument / pow2z q11EdgeS000G009082P04LogK) = N3.frac (4287157899540047787683904472033217499601321) (6250663688068656715014530933846232100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250663688068656715014530933846232100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754124713134 : Int)-1) * 6250663688068656715014530933846232100000000 < (4287157899540047787683904472033217499601321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379484718170176587184458583860914449892095 rfl
  have hInt18 : (4287157899540047787683904472033217499601321 : Int) * 1099511627776 ≤ (754124713134 : Int) * 6250663688068656715014530933846232100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5871178969898480127830072349985317650107904 rfl
  have hBridge19 : (rup (q11EdgeS000G009082P04LogArgument / pow2z q11EdgeS000G009082P04LogK)) = N3.frac (754124713134) 1099511627776 := root129_rup_cert (754124713134 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P04LogUp = N3.frac (377062356567) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754124713134 : Int) * 549755813888 = (377062356567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G009082P04LogArgument / pow2z q11EdgeS000G009082P04LogK)) = q11EdgeS000G009082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P04LogY_exact : logCoordinate q11EdgeS000G009082P04LogDown = q11EdgeS000G009082P04LogY := by
  have hBridge1 : q11EdgeS000G009082P04LogDown = N3.frac (754124713133) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((754124713133 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345386914643 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082P04LogDown - (1 : Rat)) = N3.frac (-345386914643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((754124713133 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853636340909 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082P04LogDown + (1 : Rat)) = N3.frac (1853636340909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345386914643 : Int) * 1099511627776 * (1853636340909 : Int) = (-345386914643 : Int) * 1099511627776 * (1853636340909 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082P04LogDown - (1 : Rat)) / (q11EdgeS000G009082P04LogDown + (1 : Rat))) = N3.frac (-345386914643) (1853636340909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082P04LogDown = ((q11EdgeS000G009082P04LogDown - (1 : Rat)) / (q11EdgeS000G009082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082P04LogDown = N3.frac (-345386914643) (1853636340909) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082P04LogY = N3.frac (-345386914643) (1853636340909) := rfl
  have hInt23 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345386914643 : Int) * 1853636340909 = (-345386914643 : Int) * 1853636340909 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082P04LogDown = q11EdgeS000G009082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082P04LogH0 : Rat := ((20728452271015934891580464570026090683890160644141672321540305383028561116451112239758378817633691943689414369913876728509708 : Rat) / 20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265)
def q11EdgeS000G009082P04LogH1 : Rat := ((2029892297088059971130622198600304601264949049814116378115070585744681324482807182772053221830330707 : Rat) / 5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065)
def q11EdgeS000G009082P04LogH2 : Rat := ((355898277830379741519773524817051695075502031033690054990817417149781745248 : Rat) / 1735263500113688099069656230249250384224298601304296481082828448275012202865)
def q11EdgeS000G009082P04LogH3 : Rat := ((14830112412842466166281815920660175933564247360815 : Rat) / 101005810271336213137077585009564038400278128809333)
def q11EdgeS000G009082P04LogH4 : Rat := ((479867575493618146256372 : Rat) / 4199516058635952348489899)
def q11EdgeS000G009082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P04LogP1 : Rat := ((119292120806610967817449 : Rat) / 3435967684338506466946281)
def q11EdgeS000G009082P04LogP2 : Rat := ((14230610086539065383011781807161746394588867601 : Rat) / 11805873927818518418619457988130861631201339730961)
def q11EdgeS000G009082P04LogP3 : Rat := ((1697599657595194746894114633252387064458204355753256611587855398569849 : Rat) / 40564601301358942575654301486346112877970616653866670986351833855779506041)
def q11EdgeS000G009082P04LogP4 : Rat := ((202510263435107385949292421970816149570201246949494278032372858027009567672357126639507495201 : Rat) / 139378659199545051843967433195511327860997572312198103889385371311207800185133853002045447861983521)
def q11EdgeS000G009082P04LogP5 : Rat := ((24157878810279442079907828180999307600981596806907058190900005746777264988924006953708190030652378042165231811562249 : Rat) / 478900568896066683131324472121698666820381475776041126247617119012306539346055353311479379436756813176311229892232414235401)
def q11EdgeS000G009082P04LogP6 : Rat := ((2881844597467322445705558420186215330977485533169092563294046208241735155137106952431157876495615116437420418899921378671194025714531882801 : Rat) / 1645486878738211617543870377771180872318138373744778057516046295327035952359599358992253127025845419592580418218534401206365527108409265777955493681)
theorem q11EdgeS000G009082P04LogH6_exact : hsum (q11EdgeS000G009082P04LogY ^ 2) 6 0 = q11EdgeS000G009082P04LogH6 := by
  have hBridge1 : q11EdgeS000G009082P04LogY = N3.frac (-345386914643) (1853636340909) := rfl
  have hInt2 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345386914643 : Int) * (-345386914643 : Int) * (3435967684338506466946281 : Int) = (119292120806610967817449 : Int) * 1853636340909 * 1853636340909 := rfl
  have hBridge6 : (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) = N3.frac (119292120806610967817449) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P04LogY ^ 2) = (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) := pow_two q11EdgeS000G009082P04LogY
  have hBridge8 : (q11EdgeS000G009082P04LogY ^ 2) = N3.frac (119292120806610967817449) (3435967684338506466946281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082P04LogH5_exact : hsum (q11EdgeS000G009082P04LogY ^ 2) 5 1 = q11EdgeS000G009082P04LogH5 := by
  have hBridge1 : q11EdgeS000G009082P04LogY = N3.frac (-345386914643) (1853636340909) := rfl
  have hInt2 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345386914643 : Int) * (-345386914643 : Int) * (3435967684338506466946281 : Int) = (119292120806610967817449 : Int) * 1853636340909 * 1853636340909 := rfl
  have hBridge6 : (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) = N3.frac (119292120806610967817449) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P04LogY ^ 2) = (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) := pow_two q11EdgeS000G009082P04LogY
  have hBridge8 : (q11EdgeS000G009082P04LogY ^ 2) = N3.frac (119292120806610967817449) (3435967684338506466946281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119292120806610967817449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3435967684338506466946281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH6)) = q11EdgeS000G009082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P04LogY ^ 2) 5 0 q11EdgeS000G009082P04LogH6 q11EdgeS000G009082P04LogH5 q11EdgeS000G009082P04LogH6_exact hBridge32
theorem q11EdgeS000G009082P04LogH4_exact : hsum (q11EdgeS000G009082P04LogY ^ 2) 4 2 = q11EdgeS000G009082P04LogH4 := by
  have hBridge1 : q11EdgeS000G009082P04LogY = N3.frac (-345386914643) (1853636340909) := rfl
  have hInt2 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345386914643 : Int) * (-345386914643 : Int) * (3435967684338506466946281 : Int) = (119292120806610967817449 : Int) * 1853636340909 * 1853636340909 := rfl
  have hBridge6 : (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) = N3.frac (119292120806610967817449) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P04LogY ^ 2) = (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) := pow_two q11EdgeS000G009082P04LogY
  have hBridge8 : (q11EdgeS000G009082P04LogY ^ 2) = N3.frac (119292120806610967817449) (3435967684338506466946281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P04LogH4 = N3.frac (479867575493618146256372) (4199516058635952348489899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37795644527723571136409091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119292120806610967817449 : Int) * (1 : Int) * (37795644527723571136409091 : Int) = (119292120806610967817449 : Int) * 3435967684338506466946281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH5) = N3.frac (119292120806610967817449) (37795644527723571136409091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37795644527723571136409091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4199516058635952348489899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37795644527723571136409091 + (119292120806610967817449 : Int) * 9) * (4199516058635952348489899 : Int) = (479867575493618146256372 : Int) * 9 * 37795644527723571136409091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH5)) = N3.frac (479867575493618146256372) (4199516058635952348489899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4199516058635952348489899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4199516058635952348489899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (479867575493618146256372 : Int) * 4199516058635952348489899 = (479867575493618146256372 : Int) * 4199516058635952348489899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH5)) = q11EdgeS000G009082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P04LogY ^ 2) 4 1 q11EdgeS000G009082P04LogH5 q11EdgeS000G009082P04LogH4 q11EdgeS000G009082P04LogH5_exact hBridge32
theorem q11EdgeS000G009082P04LogH3_exact : hsum (q11EdgeS000G009082P04LogY ^ 2) 3 3 = q11EdgeS000G009082P04LogH3 := by
  have hBridge1 : q11EdgeS000G009082P04LogY = N3.frac (-345386914643) (1853636340909) := rfl
  have hInt2 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345386914643 : Int) * (-345386914643 : Int) * (3435967684338506466946281 : Int) = (119292120806610967817449 : Int) * 1853636340909 * 1853636340909 := rfl
  have hBridge6 : (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) = N3.frac (119292120806610967817449) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P04LogY ^ 2) = (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) := pow_two q11EdgeS000G009082P04LogY
  have hBridge8 : (q11EdgeS000G009082P04LogY ^ 2) = N3.frac (119292120806610967817449) (3435967684338506466946281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P04LogH3 = N3.frac (14830112412842466166281815920660175933564247360815) (101005810271336213137077585009564038400278128809333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P04LogH4 = N3.frac (479867575493618146256372) (4199516058635952348489899) := rfl
  have hInt19 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4199516058635952348489899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14429401467333744733868226429937719771468304115619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119292120806610967817449 : Int) * (479867575493618146256372 : Int) * (14429401467333744733868226429937719771468304115619 : Int) = (57244420786960204630512784388922308870849035028 : Int) * 3435967684338506466946281 * 4199516058635952348489899 := rfl
  have hBridge23 : ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH4) = N3.frac (57244420786960204630512784388922308870849035028) (14429401467333744733868226429937719771468304115619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14429401467333744733868226429937719771468304115619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101005810271336213137077585009564038400278128809333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14429401467333744733868226429937719771468304115619 + (57244420786960204630512784388922308870849035028 : Int) * 7) * (101005810271336213137077585009564038400278128809333 : Int) = (14830112412842466166281815920660175933564247360815 : Int) * 7 * 14429401467333744733868226429937719771468304115619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH4)) = N3.frac (14830112412842466166281815920660175933564247360815) (101005810271336213137077585009564038400278128809333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101005810271336213137077585009564038400278128809333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101005810271336213137077585009564038400278128809333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14830112412842466166281815920660175933564247360815 : Int) * 101005810271336213137077585009564038400278128809333 = (14830112412842466166281815920660175933564247360815 : Int) * 101005810271336213137077585009564038400278128809333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH4)) = q11EdgeS000G009082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P04LogY ^ 2) 3 2 q11EdgeS000G009082P04LogH4 q11EdgeS000G009082P04LogH3 q11EdgeS000G009082P04LogH4_exact hBridge32
theorem q11EdgeS000G009082P04LogH2_exact : hsum (q11EdgeS000G009082P04LogY ^ 2) 2 4 = q11EdgeS000G009082P04LogH2 := by
  have hBridge1 : q11EdgeS000G009082P04LogY = N3.frac (-345386914643) (1853636340909) := rfl
  have hInt2 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345386914643 : Int) * (-345386914643 : Int) * (3435967684338506466946281 : Int) = (119292120806610967817449 : Int) * 1853636340909 * 1853636340909 := rfl
  have hBridge6 : (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) = N3.frac (119292120806610967817449) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P04LogY ^ 2) = (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) := pow_two q11EdgeS000G009082P04LogY
  have hBridge8 : (q11EdgeS000G009082P04LogY ^ 2) = N3.frac (119292120806610967817449) (3435967684338506466946281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P04LogH2 = N3.frac (355898277830379741519773524817051695075502031033690054990817417149781745248) (1735263500113688099069656230249250384224298601304296481082828448275012202865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P04LogH3 = N3.frac (14830112412842466166281815920660175933564247360815) (101005810271336213137077585009564038400278128809333) := rfl
  have hInt19 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101005810271336213137077585009564038400278128809333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (347052700022737619813931246049850076844859720260859296216565689655002440573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119292120806610967817449 : Int) * (14830112412842466166281815920660175933564247360815 : Int) * (347052700022737619813931246049850076844859720260859296216565689655002440573 : Int) = (1769115561528424341168455753440323646128462154566151754850345498955860935 : Int) * 3435967684338506466946281 * 101005810271336213137077585009564038400278128809333 := rfl
  have hBridge23 : ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH3) = N3.frac (1769115561528424341168455753440323646128462154566151754850345498955860935) (347052700022737619813931246049850076844859720260859296216565689655002440573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (347052700022737619813931246049850076844859720260859296216565689655002440573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1735263500113688099069656230249250384224298601304296481082828448275012202865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 347052700022737619813931246049850076844859720260859296216565689655002440573 + (1769115561528424341168455753440323646128462154566151754850345498955860935 : Int) * 5) * (1735263500113688099069656230249250384224298601304296481082828448275012202865 : Int) = (355898277830379741519773524817051695075502031033690054990817417149781745248 : Int) * 5 * 347052700022737619813931246049850076844859720260859296216565689655002440573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH3)) = N3.frac (355898277830379741519773524817051695075502031033690054990817417149781745248) (1735263500113688099069656230249250384224298601304296481082828448275012202865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1735263500113688099069656230249250384224298601304296481082828448275012202865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1735263500113688099069656230249250384224298601304296481082828448275012202865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (355898277830379741519773524817051695075502031033690054990817417149781745248 : Int) * 1735263500113688099069656230249250384224298601304296481082828448275012202865 = (355898277830379741519773524817051695075502031033690054990817417149781745248 : Int) * 1735263500113688099069656230249250384224298601304296481082828448275012202865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH3)) = q11EdgeS000G009082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P04LogY ^ 2) 2 3 q11EdgeS000G009082P04LogH3 q11EdgeS000G009082P04LogH2 q11EdgeS000G009082P04LogH3_exact hBridge32
theorem q11EdgeS000G009082P04LogH1_exact : hsum (q11EdgeS000G009082P04LogY ^ 2) 1 5 = q11EdgeS000G009082P04LogH1 := by
  have hBridge1 : q11EdgeS000G009082P04LogY = N3.frac (-345386914643) (1853636340909) := rfl
  have hInt2 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345386914643 : Int) * (-345386914643 : Int) * (3435967684338506466946281 : Int) = (119292120806610967817449 : Int) * 1853636340909 * 1853636340909 := rfl
  have hBridge6 : (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) = N3.frac (119292120806610967817449) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P04LogY ^ 2) = (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) := pow_two q11EdgeS000G009082P04LogY
  have hBridge8 : (q11EdgeS000G009082P04LogY ^ 2) = N3.frac (119292120806610967817449) (3435967684338506466946281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P04LogH1 = N3.frac (2029892297088059971130622198600304601264949049814116378115070585744681324482807182772053221830330707) (5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P04LogH2 = N3.frac (355898277830379741519773524817051695075502031033690054990817417149781745248) (1735263500113688099069656230249250384224298601304296481082828448275012202865) := rfl
  have hInt19 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1735263500113688099069656230249250384224298601304296481082828448275012202865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119292120806610967817449 : Int) * (355898277830379741519773524817051695075502031033690054990817417149781745248 : Int) * (5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065 : Int) = (42455860353806454096271762293939370654428111288328600433093994825607136657750389965108872687232352 : Int) * 3435967684338506466946281 * 1735263500113688099069656230249250384224298601304296481082828448275012202865 := rfl
  have hBridge23 : ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH2) = N3.frac (42455860353806454096271762293939370654428111288328600433093994825607136657750389965108872687232352) (5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065 + (42455860353806454096271762293939370654428111288328600433093994825607136657750389965108872687232352 : Int) * 3) * (5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065 : Int) = (2029892297088059971130622198600304601264949049814116378115070585744681324482807182772053221830330707 : Int) * 3 * 5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH2)) = N3.frac (2029892297088059971130622198600304601264949049814116378115070585744681324482807182772053221830330707) (5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2029892297088059971130622198600304601264949049814116378115070585744681324482807182772053221830330707 : Int) * 5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065 = (2029892297088059971130622198600304601264949049814116378115070585744681324482807182772053221830330707 : Int) * 5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH2)) = q11EdgeS000G009082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P04LogY ^ 2) 1 4 q11EdgeS000G009082P04LogH2 q11EdgeS000G009082P04LogH1 q11EdgeS000G009082P04LogH2_exact hBridge32
theorem q11EdgeS000G009082P04LogH0_exact : hsum (q11EdgeS000G009082P04LogY ^ 2) 0 6 = q11EdgeS000G009082P04LogH0 := by
  have hBridge1 : q11EdgeS000G009082P04LogY = N3.frac (-345386914643) (1853636340909) := rfl
  have hInt2 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345386914643 : Int) * (-345386914643 : Int) * (3435967684338506466946281 : Int) = (119292120806610967817449 : Int) * 1853636340909 * 1853636340909 := rfl
  have hBridge6 : (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) = N3.frac (119292120806610967817449) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P04LogY ^ 2) = (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) := pow_two q11EdgeS000G009082P04LogY
  have hBridge8 : (q11EdgeS000G009082P04LogY ^ 2) = N3.frac (119292120806610967817449) (3435967684338506466946281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P04LogH0 = N3.frac (20728452271015934891580464570026090683890160644141672321540305383028561116451112239758378817633691943689414369913876728509708) (20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P04LogH1 = N3.frac (2029892297088059971130622198600304601264949049814116378115070585744681324482807182772053221830330707) (5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065) := rfl
  have hInt19 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119292120806610967817449 : Int) * (2029892297088059971130622198600304601264949049814116378115070585744681324482807182772053221830330707 : Int) * (20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265 : Int) = (242150157128637890962695484820092158796064180388801920947795291946559155536522125878427586172428268924989535635045675106443 : Int) * 3435967684338506466946281 * 5962309310202760551103051308919095691831562815577363333045929772757222563475170378420833047429295065 := rfl
  have hBridge23 : ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH1) = N3.frac (242150157128637890962695484820092158796064180388801920947795291946559155536522125878427586172428268924989535635045675106443) (20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265 + (242150157128637890962695484820092158796064180388801920947795291946559155536522125878427586172428268924989535635045675106443 : Int) * 1) * (20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265 : Int) = (20728452271015934891580464570026090683890160644141672321540305383028561116451112239758378817633691943689414369913876728509708 : Int) * 1 * 20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH1)) = N3.frac (20728452271015934891580464570026090683890160644141672321540305383028561116451112239758378817633691943689414369913876728509708) (20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20728452271015934891580464570026090683890160644141672321540305383028561116451112239758378817633691943689414369913876728509708 : Int) * 20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265 = (20728452271015934891580464570026090683890160644141672321540305383028561116451112239758378817633691943689414369913876728509708 : Int) * 20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P04LogY ^ 2) * q11EdgeS000G009082P04LogH1)) = q11EdgeS000G009082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P04LogY ^ 2) 0 5 q11EdgeS000G009082P04LogH1 q11EdgeS000G009082P04LogH0 q11EdgeS000G009082P04LogH1_exact hBridge32
theorem q11EdgeS000G009082P04LogP0_exact : (q11EdgeS000G009082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P04LogP0 := by
  have hBridge1 : q11EdgeS000G009082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082P04LogP1_exact : (q11EdgeS000G009082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P04LogP1 := by
  have hBridge1 : q11EdgeS000G009082P04LogP1 = N3.frac (119292120806610967817449) (3435967684338506466946281) := rfl
  have hBridge2 : q11EdgeS000G009082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P04LogY = N3.frac (-345386914643) (1853636340909) := rfl
  have hInt4 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345386914643 : Int) * (-345386914643 : Int) * (3435967684338506466946281 : Int) = (119292120806610967817449 : Int) * 1853636340909 * 1853636340909 := rfl
  have hBridge8 : (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) = N3.frac (119292120806610967817449) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P04LogY ^ 2) = (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) := pow_two q11EdgeS000G009082P04LogY
  have hBridge10 : (q11EdgeS000G009082P04LogY ^ 2) = N3.frac (119292120806610967817449) (3435967684338506466946281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119292120806610967817449 : Int) * (3435967684338506466946281 : Int) = (119292120806610967817449 : Int) * 1 * 3435967684338506466946281 := rfl
  have hBridge15 : (q11EdgeS000G009082P04LogP0 * (q11EdgeS000G009082P04LogY ^ 2)) = N3.frac (119292120806610967817449) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119292120806610967817449 : Int) * 3435967684338506466946281 = (119292120806610967817449 : Int) * 3435967684338506466946281 := rfl
  have hBridge19 : (q11EdgeS000G009082P04LogP0 * (q11EdgeS000G009082P04LogY ^ 2)) = q11EdgeS000G009082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P04LogY ^ 2) 0 q11EdgeS000G009082P04LogP0 q11EdgeS000G009082P04LogP1 q11EdgeS000G009082P04LogP0_exact hBridge19
theorem q11EdgeS000G009082P04LogP2_exact : (q11EdgeS000G009082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P04LogP2 := by
  have hBridge1 : q11EdgeS000G009082P04LogP2 = N3.frac (14230610086539065383011781807161746394588867601) (11805873927818518418619457988130861631201339730961) := rfl
  have hBridge2 : q11EdgeS000G009082P04LogP1 = N3.frac (119292120806610967817449) (3435967684338506466946281) := rfl
  have hBridge3 : q11EdgeS000G009082P04LogY = N3.frac (-345386914643) (1853636340909) := rfl
  have hInt4 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345386914643 : Int) * (-345386914643 : Int) * (3435967684338506466946281 : Int) = (119292120806610967817449 : Int) * 1853636340909 * 1853636340909 := rfl
  have hBridge8 : (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) = N3.frac (119292120806610967817449) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P04LogY ^ 2) = (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) := pow_two q11EdgeS000G009082P04LogY
  have hBridge10 : (q11EdgeS000G009082P04LogY ^ 2) = N3.frac (119292120806610967817449) (3435967684338506466946281) := hBridge9.trans hBridge8
  have hInt11 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11805873927818518418619457988130861631201339730961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119292120806610967817449 : Int) * (119292120806610967817449 : Int) * (11805873927818518418619457988130861631201339730961 : Int) = (14230610086539065383011781807161746394588867601 : Int) * 3435967684338506466946281 * 3435967684338506466946281 := rfl
  have hBridge15 : (q11EdgeS000G009082P04LogP1 * (q11EdgeS000G009082P04LogY ^ 2)) = N3.frac (14230610086539065383011781807161746394588867601) (11805873927818518418619457988130861631201339730961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11805873927818518418619457988130861631201339730961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11805873927818518418619457988130861631201339730961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14230610086539065383011781807161746394588867601 : Int) * 11805873927818518418619457988130861631201339730961 = (14230610086539065383011781807161746394588867601 : Int) * 11805873927818518418619457988130861631201339730961 := rfl
  have hBridge19 : (q11EdgeS000G009082P04LogP1 * (q11EdgeS000G009082P04LogY ^ 2)) = q11EdgeS000G009082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P04LogY ^ 2) 1 q11EdgeS000G009082P04LogP1 q11EdgeS000G009082P04LogP2 q11EdgeS000G009082P04LogP1_exact hBridge19
theorem q11EdgeS000G009082P04LogP3_exact : (q11EdgeS000G009082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P04LogP3 := by
  have hBridge1 : q11EdgeS000G009082P04LogP3 = N3.frac (1697599657595194746894114633252387064458204355753256611587855398569849) (40564601301358942575654301486346112877970616653866670986351833855779506041) := rfl
  have hBridge2 : q11EdgeS000G009082P04LogP2 = N3.frac (14230610086539065383011781807161746394588867601) (11805873927818518418619457988130861631201339730961) := rfl
  have hBridge3 : q11EdgeS000G009082P04LogY = N3.frac (-345386914643) (1853636340909) := rfl
  have hInt4 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345386914643 : Int) * (-345386914643 : Int) * (3435967684338506466946281 : Int) = (119292120806610967817449 : Int) * 1853636340909 * 1853636340909 := rfl
  have hBridge8 : (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) = N3.frac (119292120806610967817449) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P04LogY ^ 2) = (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) := pow_two q11EdgeS000G009082P04LogY
  have hBridge10 : (q11EdgeS000G009082P04LogY ^ 2) = N3.frac (119292120806610967817449) (3435967684338506466946281) := hBridge9.trans hBridge8
  have hInt11 : (11805873927818518418619457988130861631201339730961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40564601301358942575654301486346112877970616653866670986351833855779506041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14230610086539065383011781807161746394588867601 : Int) * (119292120806610967817449 : Int) * (40564601301358942575654301486346112877970616653866670986351833855779506041 : Int) = (1697599657595194746894114633252387064458204355753256611587855398569849 : Int) * 11805873927818518418619457988130861631201339730961 * 3435967684338506466946281 := rfl
  have hBridge15 : (q11EdgeS000G009082P04LogP2 * (q11EdgeS000G009082P04LogY ^ 2)) = N3.frac (1697599657595194746894114633252387064458204355753256611587855398569849) (40564601301358942575654301486346112877970616653866670986351833855779506041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40564601301358942575654301486346112877970616653866670986351833855779506041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40564601301358942575654301486346112877970616653866670986351833855779506041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1697599657595194746894114633252387064458204355753256611587855398569849 : Int) * 40564601301358942575654301486346112877970616653866670986351833855779506041 = (1697599657595194746894114633252387064458204355753256611587855398569849 : Int) * 40564601301358942575654301486346112877970616653866670986351833855779506041 := rfl
  have hBridge19 : (q11EdgeS000G009082P04LogP2 * (q11EdgeS000G009082P04LogY ^ 2)) = q11EdgeS000G009082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P04LogY ^ 2) 2 q11EdgeS000G009082P04LogP2 q11EdgeS000G009082P04LogP3 q11EdgeS000G009082P04LogP2_exact hBridge19
theorem q11EdgeS000G009082P04LogP4_exact : (q11EdgeS000G009082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P04LogP4 := by
  have hBridge1 : q11EdgeS000G009082P04LogP4 = N3.frac (202510263435107385949292421970816149570201246949494278032372858027009567672357126639507495201) (139378659199545051843967433195511327860997572312198103889385371311207800185133853002045447861983521) := rfl
  have hBridge2 : q11EdgeS000G009082P04LogP3 = N3.frac (1697599657595194746894114633252387064458204355753256611587855398569849) (40564601301358942575654301486346112877970616653866670986351833855779506041) := rfl
  have hBridge3 : q11EdgeS000G009082P04LogY = N3.frac (-345386914643) (1853636340909) := rfl
  have hInt4 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345386914643 : Int) * (-345386914643 : Int) * (3435967684338506466946281 : Int) = (119292120806610967817449 : Int) * 1853636340909 * 1853636340909 := rfl
  have hBridge8 : (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) = N3.frac (119292120806610967817449) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P04LogY ^ 2) = (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) := pow_two q11EdgeS000G009082P04LogY
  have hBridge10 : (q11EdgeS000G009082P04LogY ^ 2) = N3.frac (119292120806610967817449) (3435967684338506466946281) := hBridge9.trans hBridge8
  have hInt11 : (40564601301358942575654301486346112877970616653866670986351833855779506041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139378659199545051843967433195511327860997572312198103889385371311207800185133853002045447861983521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1697599657595194746894114633252387064458204355753256611587855398569849 : Int) * (119292120806610967817449 : Int) * (139378659199545051843967433195511327860997572312198103889385371311207800185133853002045447861983521 : Int) = (202510263435107385949292421970816149570201246949494278032372858027009567672357126639507495201 : Int) * 40564601301358942575654301486346112877970616653866670986351833855779506041 * 3435967684338506466946281 := rfl
  have hBridge15 : (q11EdgeS000G009082P04LogP3 * (q11EdgeS000G009082P04LogY ^ 2)) = N3.frac (202510263435107385949292421970816149570201246949494278032372858027009567672357126639507495201) (139378659199545051843967433195511327860997572312198103889385371311207800185133853002045447861983521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139378659199545051843967433195511327860997572312198103889385371311207800185133853002045447861983521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139378659199545051843967433195511327860997572312198103889385371311207800185133853002045447861983521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202510263435107385949292421970816149570201246949494278032372858027009567672357126639507495201 : Int) * 139378659199545051843967433195511327860997572312198103889385371311207800185133853002045447861983521 = (202510263435107385949292421970816149570201246949494278032372858027009567672357126639507495201 : Int) * 139378659199545051843967433195511327860997572312198103889385371311207800185133853002045447861983521 := rfl
  have hBridge19 : (q11EdgeS000G009082P04LogP3 * (q11EdgeS000G009082P04LogY ^ 2)) = q11EdgeS000G009082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P04LogY ^ 2) 3 q11EdgeS000G009082P04LogP3 q11EdgeS000G009082P04LogP4 q11EdgeS000G009082P04LogP3_exact hBridge19
theorem q11EdgeS000G009082P04LogP5_exact : (q11EdgeS000G009082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P04LogP5 := by
  have hBridge1 : q11EdgeS000G009082P04LogP5 = N3.frac (24157878810279442079907828180999307600981596806907058190900005746777264988924006953708190030652378042165231811562249) (478900568896066683131324472121698666820381475776041126247617119012306539346055353311479379436756813176311229892232414235401) := rfl
  have hBridge2 : q11EdgeS000G009082P04LogP4 = N3.frac (202510263435107385949292421970816149570201246949494278032372858027009567672357126639507495201) (139378659199545051843967433195511327860997572312198103889385371311207800185133853002045447861983521) := rfl
  have hBridge3 : q11EdgeS000G009082P04LogY = N3.frac (-345386914643) (1853636340909) := rfl
  have hInt4 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345386914643 : Int) * (-345386914643 : Int) * (3435967684338506466946281 : Int) = (119292120806610967817449 : Int) * 1853636340909 * 1853636340909 := rfl
  have hBridge8 : (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) = N3.frac (119292120806610967817449) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P04LogY ^ 2) = (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) := pow_two q11EdgeS000G009082P04LogY
  have hBridge10 : (q11EdgeS000G009082P04LogY ^ 2) = N3.frac (119292120806610967817449) (3435967684338506466946281) := hBridge9.trans hBridge8
  have hInt11 : (139378659199545051843967433195511327860997572312198103889385371311207800185133853002045447861983521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (478900568896066683131324472121698666820381475776041126247617119012306539346055353311479379436756813176311229892232414235401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202510263435107385949292421970816149570201246949494278032372858027009567672357126639507495201 : Int) * (119292120806610967817449 : Int) * (478900568896066683131324472121698666820381475776041126247617119012306539346055353311479379436756813176311229892232414235401 : Int) = (24157878810279442079907828180999307600981596806907058190900005746777264988924006953708190030652378042165231811562249 : Int) * 139378659199545051843967433195511327860997572312198103889385371311207800185133853002045447861983521 * 3435967684338506466946281 := rfl
  have hBridge15 : (q11EdgeS000G009082P04LogP4 * (q11EdgeS000G009082P04LogY ^ 2)) = N3.frac (24157878810279442079907828180999307600981596806907058190900005746777264988924006953708190030652378042165231811562249) (478900568896066683131324472121698666820381475776041126247617119012306539346055353311479379436756813176311229892232414235401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (478900568896066683131324472121698666820381475776041126247617119012306539346055353311479379436756813176311229892232414235401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (478900568896066683131324472121698666820381475776041126247617119012306539346055353311479379436756813176311229892232414235401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24157878810279442079907828180999307600981596806907058190900005746777264988924006953708190030652378042165231811562249 : Int) * 478900568896066683131324472121698666820381475776041126247617119012306539346055353311479379436756813176311229892232414235401 = (24157878810279442079907828180999307600981596806907058190900005746777264988924006953708190030652378042165231811562249 : Int) * 478900568896066683131324472121698666820381475776041126247617119012306539346055353311479379436756813176311229892232414235401 := rfl
  have hBridge19 : (q11EdgeS000G009082P04LogP4 * (q11EdgeS000G009082P04LogY ^ 2)) = q11EdgeS000G009082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P04LogY ^ 2) 4 q11EdgeS000G009082P04LogP4 q11EdgeS000G009082P04LogP5 q11EdgeS000G009082P04LogP4_exact hBridge19
theorem q11EdgeS000G009082P04LogP6_exact : (q11EdgeS000G009082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P04LogP6 := by
  have hBridge1 : q11EdgeS000G009082P04LogP6 = N3.frac (2881844597467322445705558420186215330977485533169092563294046208241735155137106952431157876495615116437420418899921378671194025714531882801) (1645486878738211617543870377771180872318138373744778057516046295327035952359599358992253127025845419592580418218534401206365527108409265777955493681) := rfl
  have hBridge2 : q11EdgeS000G009082P04LogP5 = N3.frac (24157878810279442079907828180999307600981596806907058190900005746777264988924006953708190030652378042165231811562249) (478900568896066683131324472121698666820381475776041126247617119012306539346055353311479379436756813176311229892232414235401) := rfl
  have hBridge3 : q11EdgeS000G009082P04LogY = N3.frac (-345386914643) (1853636340909) := rfl
  have hInt4 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345386914643 : Int) * (-345386914643 : Int) * (3435967684338506466946281 : Int) = (119292120806610967817449 : Int) * 1853636340909 * 1853636340909 := rfl
  have hBridge8 : (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) = N3.frac (119292120806610967817449) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P04LogY ^ 2) = (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) := pow_two q11EdgeS000G009082P04LogY
  have hBridge10 : (q11EdgeS000G009082P04LogY ^ 2) = N3.frac (119292120806610967817449) (3435967684338506466946281) := hBridge9.trans hBridge8
  have hInt11 : (478900568896066683131324472121698666820381475776041126247617119012306539346055353311479379436756813176311229892232414235401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1645486878738211617543870377771180872318138373744778057516046295327035952359599358992253127025845419592580418218534401206365527108409265777955493681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24157878810279442079907828180999307600981596806907058190900005746777264988924006953708190030652378042165231811562249 : Int) * (119292120806610967817449 : Int) * (1645486878738211617543870377771180872318138373744778057516046295327035952359599358992253127025845419592580418218534401206365527108409265777955493681 : Int) = (2881844597467322445705558420186215330977485533169092563294046208241735155137106952431157876495615116437420418899921378671194025714531882801 : Int) * 478900568896066683131324472121698666820381475776041126247617119012306539346055353311479379436756813176311229892232414235401 * 3435967684338506466946281 := rfl
  have hBridge15 : (q11EdgeS000G009082P04LogP5 * (q11EdgeS000G009082P04LogY ^ 2)) = N3.frac (2881844597467322445705558420186215330977485533169092563294046208241735155137106952431157876495615116437420418899921378671194025714531882801) (1645486878738211617543870377771180872318138373744778057516046295327035952359599358992253127025845419592580418218534401206365527108409265777955493681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1645486878738211617543870377771180872318138373744778057516046295327035952359599358992253127025845419592580418218534401206365527108409265777955493681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1645486878738211617543870377771180872318138373744778057516046295327035952359599358992253127025845419592580418218534401206365527108409265777955493681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2881844597467322445705558420186215330977485533169092563294046208241735155137106952431157876495615116437420418899921378671194025714531882801 : Int) * 1645486878738211617543870377771180872318138373744778057516046295327035952359599358992253127025845419592580418218534401206365527108409265777955493681 = (2881844597467322445705558420186215330977485533169092563294046208241735155137106952431157876495615116437420418899921378671194025714531882801 : Int) * 1645486878738211617543870377771180872318138373744778057516046295327035952359599358992253127025845419592580418218534401206365527108409265777955493681 := rfl
  have hBridge19 : (q11EdgeS000G009082P04LogP5 * (q11EdgeS000G009082P04LogY ^ 2)) = q11EdgeS000G009082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P04LogY ^ 2) 5 q11EdgeS000G009082P04LogP5 q11EdgeS000G009082P04LogP6 q11EdgeS000G009082P04LogP5_exact hBridge19
def q11EdgeS000G009082P04LogPositive : QI := ⟨((1109660924291 : Rat) / 1099511627776), ((1109660925781 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082P04LogPositive_exact : logPos q11EdgeS000G009082P04LogArgument q11EdgeS000G009082P04LogK = q11EdgeS000G009082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082P04LogArgument q11EdgeS000G009082P04LogK q11EdgeS000G009082P04LogDown q11EdgeS000G009082P04LogUp q11EdgeS000G009082P04LogY q11EdgeS000G009082P04LogH0 q11EdgeS000G009082P04LogP6 q11EdgeS000G009082P04LogPositive
    q11EdgeS000G009082P04LogDown_exact q11EdgeS000G009082P04LogUp_exact q11EdgeS000G009082P04LogY_exact q11EdgeS000G009082P04LogH0_exact q11EdgeS000G009082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P04LogDown = N3.frac (754124713133) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G009082P04LogUp = N3.frac (377062356567) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G009082P04LogY = N3.frac (-345386914643) (1853636340909) := rfl
  have hBridge7 : q11EdgeS000G009082P04LogH0 = N3.frac (20728452271015934891580464570026090683890160644141672321540305383028561116451112239758378817633691943689414369913876728509708) (20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265) := rfl
  have hBridge8 : q11EdgeS000G009082P04LogP6 = N3.frac (2881844597467322445705558420186215330977485533169092563294046208241735155137106952431157876495615116437420418899921378671194025714531882801) (1645486878738211617543870377771180872318138373744778057516046295327035952359599358992253127025845419592580418218534401206365527108409265777955493681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (754124713133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754124713132 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853636340909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853636340908 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345386914643 : Int) * 1 < (0 : Int) * 1853636340909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345386914642 rfl
  have hBridge16 : q11EdgeS000G009082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G009082P04LogY) = N3.frac (345386914643) (1853636340909) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345386914643) (1853636340909))
  have hInt18 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37974154089142361006241652199627947350553071783988347039399993430784900427496083653763978413581225319263567492378581107668230106193667885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345386914643 : Int) * (20728452271015934891580464570026090683890160644141672321540305383028561116451112239758378817633691943689414369913876728509708 : Int) * (37974154089142361006241652199627947350553071783988347039399993430784900427496083653763978413581225319263567492378581107668230106193667885 : Int) = (-7159336175210880207291147375813887079319748409585717676119117105612239059158809086235839735630107222596012523484101768891006601592854244 : Int) * 1853636340909 * 20486302113887297000617769085205998525094096463752870400592510091082001960914590113879951231461263674764424834278831053403265 := rfl
  have hBridge22 : (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogH0) = N3.frac (-7159336175210880207291147375813887079319748409585717676119117105612239059158809086235839735630107222596012523484101768891006601592854244) (37974154089142361006241652199627947350553071783988347039399993430784900427496083653763978413581225319263567492378581107668230106193667885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37974154089142361006241652199627947350553071783988347039399993430784900427496083653763978413581225319263567492378581107668230106193667885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37974154089142361006241652199627947350553071783988347039399993430784900427496083653763978413581225319263567492378581107668230106193667885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7159336175210880207291147375813887079319748409585717676119117105612239059158809086235839735630107222596012523484101768891006601592854244 : Int) * (37974154089142361006241652199627947350553071783988347039399993430784900427496083653763978413581225319263567492378581107668230106193667885 : Int) = (-14318672350421760414582294751627774158639496819171435352238234211224478118317618172471679471260214445192025046968203537782013203185708488 : Int) * 1 * 37974154089142361006241652199627947350553071783988347039399993430784900427496083653763978413581225319263567492378581107668230106193667885 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogH0)) = N3.frac (-14318672350421760414582294751627774158639496819171435352238234211224478118317618172471679471260214445192025046968203537782013203185708488) (37974154089142361006241652199627947350553071783988347039399993430784900427496083653763978413581225319263567492378581107668230106193667885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1645486878738211617543870377771180872318138373744778057516046295327035952359599358992253127025845419592580418218534401206365527108409265777955493681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3050134276918069973662534036833567243035804743659010274380356800422652108232537800363621992057701281445848543991929027776906751067988798780280696581903511296029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345386914643 : Int) * (2881844597467322445705558420186215330977485533169092563294046208241735155137106952431157876495615116437420418899921378671194025714531882801 : Int) * (3050134276918069973662534036833567243035804743659010274380356800422652108232537800363621992057701281445848543991929027776906751067988798780280696581903511296029 : Int) = (995351413999836791536663707983506282685538789599440718444206812636085983137552321941302186822848154184751832473692449174518571722356570489691066755043 : Int) * 1853636340909 * 1645486878738211617543870377771180872318138373744778057516046295327035952359599358992253127025845419592580418218534401206365527108409265777955493681 := rfl
  have hBridge32 : ((-q11EdgeS000G009082P04LogY) * q11EdgeS000G009082P04LogP6) = N3.frac (995351413999836791536663707983506282685538789599440718444206812636085983137552321941302186822848154184751832473692449174518571722356570489691066755043) (3050134276918069973662534036833567243035804743659010274380356800422652108232537800363621992057701281445848543991929027776906751067988798780280696581903511296029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853636340909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345386914643 : Int) * (-345386914643 : Int) * (3435967684338506466946281 : Int) = (119292120806610967817449 : Int) * 1853636340909 * 1853636340909 := rfl
  have hBridge37 : (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) = N3.frac (119292120806610967817449) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G009082P04LogY ^ 2) = (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogY) := pow_two q11EdgeS000G009082P04LogY
  have hBridge39 : (q11EdgeS000G009082P04LogY ^ 2) = N3.frac (119292120806610967817449) (3435967684338506466946281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3435967684338506466946281 - (119292120806610967817449 : Int) * 1) * (3435967684338506466946281 : Int) = (3316675563531895499128832 : Int) * 1 * 3435967684338506466946281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G009082P04LogY ^ 2)) = N3.frac (3316675563531895499128832) (3435967684338506466946281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3050134276918069973662534036833567243035804743659010274380356800422652108232537800363621992057701281445848543991929027776906751067988798780280696581903511296029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3435967684338506466946281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2944237766803323288797111636859350143649415122970925411743937678372046416741758322461801737176147027974477254260664135110759606605819348145586765759380337983488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3316675563531895499128832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (995351413999836791536663707983506282685538789599440718444206812636085983137552321941302186822848154184751832473692449174518571722356570489691066755043 : Int) * 3435967684338506466946281 * (2944237766803323288797111636859350143649415122970925411743937678372046416741758322461801737176147027974477254260664135110759606605819348145586765759380337983488 : Int) = (995351413999836791536663707983506282685538789599440718444206812636085983137552321941302186822848154184751832473692449174518571722356570489691066755043 : Int) * 3050134276918069973662534036833567243035804743659010274380356800422652108232537800363621992057701281445848543991929027776906751067988798780280696581903511296029 * (3316675563531895499128832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G009082P04LogY) * q11EdgeS000G009082P04LogP6) / ((1 : Rat) - (q11EdgeS000G009082P04LogY ^ 2))) = N3.frac (995351413999836791536663707983506282685538789599440718444206812636085983137552321941302186822848154184751832473692449174518571722356570489691066755043) (2944237766803323288797111636859350143649415122970925411743937678372046416741758322461801737176147027974477254260664135110759606605819348145586765759380337983488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2944237766803323288797111636859350143649415122970925411743937678372046416741758322461801737176147027974477254260664135110759606605819348145586765759380337983488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1472118883401661644398555818429675071824707561485462705871968839186023208370879161230900868588073513987238627130332067555379803302909674072793382879690168991744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (995351413999836791536663707983506282685538789599440718444206812636085983137552321941302186822848154184751832473692449174518571722356570489691066755043 : Int) * (1472118883401661644398555818429675071824707561485462705871968839186023208370879161230900868588073513987238627130332067555379803302909674072793382879690168991744 : Int) = (995351413999836791536663707983506282685538789599440718444206812636085983137552321941302186822848154184751832473692449174518571722356570489691066755043 : Int) * 1 * 2944237766803323288797111636859350143649415122970925411743937678372046416741758322461801737176147027974477254260664135110759606605819348145586765759380337983488 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G009082P04LogY) * q11EdgeS000G009082P04LogP6) / ((1 : Rat) - (q11EdgeS000G009082P04LogY ^ 2)))) = N3.frac (995351413999836791536663707983506282685538789599440718444206812636085983137552321941302186822848154184751832473692449174518571722356570489691066755043) (1472118883401661644398555818429675071824707561485462705871968839186023208370879161230900868588073513987238627130332067555379803302909674072793382879690168991744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G009082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G009082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G009082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G009082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((377062356567 : Int) * 1099511627776 - (754124713133 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G009082P04LogUp - q11EdgeS000G009082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754124713133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (754124713133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (754124713133 : Int) = (1 : Int) * 1099511627776 * (754124713133 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G009082P04LogUp - q11EdgeS000G009082P04LogDown) / q11EdgeS000G009082P04LogDown) = N3.frac (1) (754124713133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (37974154089142361006241652199627947350553071783988347039399993430784900427496083653763978413581225319263567492378581107668230106193667885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1472118883401661644398555818429675071824707561485462705871968839186023208370879161230900868588073513987238627130332067555379803302909674072793382879690168991744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4684014629005287050359041240458057046714978604726472245956264488319164753907342785734684581871142999050304722687420214948935737781985326595251672799014174064640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14318672350421760414582294751627774158639496819171435352238234211224478118317618172471679471260214445192025046968203537782013203185708488 : Int) * 1472118883401661644398555818429675071824707561485462705871968839186023208370879161230900868588073513987238627130332067555379803302909674072793382879690168991744 - (995351413999836791536663707983506282685538789599440718444206812636085983137552321941302186822848154184751832473692449174518571722356570489691066755043 : Int) * 37974154089142361006241652199627947350553071783988347039399993430784900427496083653763978413581225319263567492378581107668230106193667885) * (4684014629005287050359041240458057046714978604726472245956264488319164753907342785734684581871142999050304722687420214948935737781985326595251672799014174064640 : Int) = (-1766171557637163449439896847073198708242168583764541989068291385589590595369734095941518835170978500146007948518403175850886817480752354711360810541475916416187 : Int) * 37974154089142361006241652199627947350553071783988347039399993430784900427496083653763978413581225319263567492378581107668230106193667885 * 1472118883401661644398555818429675071824707561485462705871968839186023208370879161230900868588073513987238627130332067555379803302909674072793382879690168991744 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P04LogY) * q11EdgeS000G009082P04LogP6) / ((1 : Rat) - (q11EdgeS000G009082P04LogY ^ 2))))) = N3.frac (-1766171557637163449439896847073198708242168583764541989068291385589590595369734095941518835170978500146007948518403175850886817480752354711360810541475916416187) (4684014629005287050359041240458057046714978604726472245956264488319164753907342785734684581871142999050304722687420214948935737781985326595251672799014174064640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G009082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4684014629005287050359041240458057046714978604726472245956264488319164753907342785734684581871142999050304722687420214948935737781985326595251672799014174064640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (446702444935349183116821407361798958465097294304511284442545365173260188475355413983791788279642391114263984936468144888776372698019535693669478683377664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1766171557637163449439896847073198708242168583764541989068291385589590595369734095941518835170978500146007948518403175850886817480752354711360810541475916416187 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4684014629005287050359041240458057046714978604726472245956264488319164753907342785734684581871142999050304722687420214948935737781985326595251672799014174064640) * (446702444935349183116821407361798958465097294304511284442545365173260188475355413983791788279642391114263984936468144888776372698019535693669478683377664000000000000000000000 : Int) = (450825835223764652267276557947693138965660408702406660524521805006145503502419562460370854269879023544348498885906595351171328341962600159145401784727748942045533726576526901 : Int) * 4684014629005287050359041240458057046714978604726472245956264488319164753907342785734684581871142999050304722687420214948935737781985326595251672799014174064640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P04LogY) * q11EdgeS000G009082P04LogP6) / ((1 : Rat) - (q11EdgeS000G009082P04LogY ^ 2))))) + ((q11EdgeS000G009082P04LogK : Rat) * L2.lo)) = N3.frac (450825835223764652267276557947693138965660408702406660524521805006145503502419562460370854269879023544348498885906595351171328341962600159145401784727748942045533726576526901) (446702444935349183116821407361798958465097294304511284442545365173260188475355413983791788279642391114263984936468144888776372698019535693669478683377664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (37974154089142361006241652199627947350553071783988347039399993430784900427496083653763978413581225319263567492378581107668230106193667885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1472118883401661644398555818429675071824707561485462705871968839186023208370879161230900868588073513987238627130332067555379803302909674072793382879690168991744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (51524160919058157553949453645038627513864764651991194705518909371510812292980770643081530400582572989553351949561622364438293115601838592547768400789155914711040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14318672350421760414582294751627774158639496819171435352238234211224478118317618172471679471260214445192025046968203537782013203185708488 : Int) * 1472118883401661644398555818429675071824707561485462705871968839186023208370879161230900868588073513987238627130332067555379803302909674072793382879690168991744 + (995351413999836791536663707983506282685538789599440718444206812636085983137552321941302186822848154184751832473692449174518571722356570489691066755043 : Int) * 37974154089142361006241652199627947350553071783988347039399993430784900427496083653763978413581225319263567492378581107668230106193667885) * (51524160919058157553949453645038627513864764651991194705518909371510812292980770643081530400582572989553351949561622364438293115601838592547768400789155914711040 : Int) = (-19427887064334198963850289910238726231818414633422246607790354950391019664541056235728044650989610424006716640769806661201283550071975881260008981677860407725047 : Int) * 37974154089142361006241652199627947350553071783988347039399993430784900427496083653763978413581225319263567492378581107668230106193667885 * 1472118883401661644398555818429675071824707561485462705871968839186023208370879161230900868588073513987238627130332067555379803302909674072793382879690168991744 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P04LogY) * q11EdgeS000G009082P04LogP6) / ((1 : Rat) - (q11EdgeS000G009082P04LogY ^ 2))))) = N3.frac (-19427887064334198963850289910238726231818414633422246607790354950391019664541056235728044650989610424006716640769806661201283550071975881260008981677860407725047) (51524160919058157553949453645038627513864764651991194705518909371510812292980770643081530400582572989553351949561622364438293115601838592547768400789155914711040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (51524160919058157553949453645038627513864764651991194705518909371510812292980770643081530400582572989553351949561622364438293115601838592547768400789155914711040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754124713133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (51524160919058157553949453645038627513864764651991194705518909371510812292980770643081530400582572989553351949561622364438293115601838592547768400789155914711040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19427887064334198963850289910238726231818414633422246607790354950391019664541056235728044650989610424006716640769806661201283550071975881260008981677860407725047 : Int) * 754124713133 + (1 : Int) * 51524160919058157553949453645038627513864764651991194705518909371510812292980770643081530400582572989553351949561622364438293115601838592547768400789155914711040) * (51524160919058157553949453645038627513864764651991194705518909371510812292980770643081530400582572989553351949561622364438293115601838592547768400789155914711040 : Int) = (-19427887064265875833707794260126013996408556237488265860506753126143682120059053669559821982834312991742448682084827571483454075582963911951209461306649031986167 : Int) * 51524160919058157553949453645038627513864764651991194705518909371510812292980770643081530400582572989553351949561622364438293115601838592547768400789155914711040 * 754124713133 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P04LogY) * q11EdgeS000G009082P04LogP6) / ((1 : Rat) - (q11EdgeS000G009082P04LogY ^ 2))))) + ((q11EdgeS000G009082P04LogUp - q11EdgeS000G009082P04LogDown) / q11EdgeS000G009082P04LogDown)) = N3.frac (-19427887064265875833707794260126013996408556237488265860506753126143682120059053669559821982834312991742448682084827571483454075582963911951209461306649031986167) (51524160919058157553949453645038627513864764651991194705518909371510812292980770643081530400582572989553351949561622364438293115601838592547768400789155914711040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G009082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (51524160919058157553949453645038627513864764651991194705518909371510812292980770643081530400582572989553351949561622364438293115601838592547768400789155914711040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4913726894288841014285035480979788543116070237349624128867999016905862073228909553821709671076066302256903834301149593776540099678214892630364265517154304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19427887064265875833707794260126013996408556237488265860506753126143682120059053669559821982834312991742448682084827571483454075582963911951209461306649031986167 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 51524160919058157553949453645038627513864764651991194705518909371510812292980770643081530400582572989553351949561622364438293115601838592547768400789155914711040) * (4913726894288841014285035480979788543116070237349624128867999016905862073228909553821709671076066302256903834301149593776540099678214892630364265517154304000000000000000000000 : Int) = (4959084194112614531705228388065235043202342343322810896449078467113441452148427931637663651103077451732069653022336565286625725481951764230251446846130845450302378637145635769 : Int) * 51524160919058157553949453645038627513864764651991194705518909371510812292980770643081530400582572989553351949561622364438293115601838592547768400789155914711040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P04LogY) * q11EdgeS000G009082P04LogP6) / ((1 : Rat) - (q11EdgeS000G009082P04LogY ^ 2))))) + ((q11EdgeS000G009082P04LogUp - q11EdgeS000G009082P04LogDown) / q11EdgeS000G009082P04LogDown)) + ((q11EdgeS000G009082P04LogK : Rat) * L2.hi)) = N3.frac (4959084194112614531705228388065235043202342343322810896449078467113441452148427931637663651103077451732069653022336565286625725481951764230251446846130845450302378637145635769) (4913726894288841014285035480979788543116070237349624128867999016905862073228909553821709671076066302256903834301149593776540099678214892630364265517154304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (446702444935349183116821407361798958465097294304511284442545365173260188475355413983791788279642391114263984936468144888776372698019535693669478683377664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109660924291 : Int) * 446702444935349183116821407361798958465097294304511284442545365173260188475355413983791788279642391114263984936468144888776372698019535693669478683377664000000000000000000000 ≤ (450825835223764652267276557947693138965660408702406660524521805006145503502419562460370854269879023544348498885906595351171328341962600159145401784727748942045533726576526901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347123736880002124365208993379266678033341376466713183454686138052687519322719195618608681044548016691140589702844453444806264483457816138562404200310450818864404751162802176 rfl
  have hInt115 : (450825835223764652267276557947693138965660408702406660524521805006145503502419562460370854269879023544348498885906595351171328341962600159145401784727748942045533726576526901 : Int) * 1099511627776 < ((1109660924291 : Int)+1) * 446702444935349183116821407361798958465097294304511284442545365173260188475355413983791788279642391114263984936468144888776372698019535693669478683377664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99578708055347058751612413982532280431755917837798100987859227120572669152636218365183107235094374423123395233623691443970108214561719555107074483067213181135595248837197823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P04LogY) * q11EdgeS000G009082P04LogP6) / ((1 : Rat) - (q11EdgeS000G009082P04LogY ^ 2))))) + ((q11EdgeS000G009082P04LogK : Rat) * L2.lo))) = N3.frac (1109660924291) 1099511627776 := root129_rdn_cert (1109660924291 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4913726894288841014285035480979788543116070237349624128867999016905862073228909553821709671076066302256903834301149593776540099678214892630364265517154304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109660925781 : Int)-1) * 4913726894288841014285035480979788543116070237349624128867999016905862073228909553821709671076066302256903834301149593776540099678214892630364265517154304000000000000000000000 < (4959084194112614531705228388065235043202342343322810896449078467113441452148427931637663651103077451732069653022336565286625725481951764230251446846130845450302378637145635769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354444975680949347271457404629168069985809011866231155162115812809278120667319785285005153872762648955417436876333972916288544325429771173291840793494926732686442747599519743 rfl
  have hInt119 : (4959084194112614531705228388065235043202342343322810896449078467113441452148427931637663651103077451732069653022336565286625725481951764230251446846130845450302378637145635769 : Int) * 1099511627776 ≤ (1109660925781 : Int) * 4913726894288841014285035480979788543116070237349624128867999016905862073228909553821709671076066302256903834301149593776540099678214892630364265517154304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4559281918607891667013578076350620473130261225483392973705883204096583952561589768536704517203303653301486397424815620860251555352785121457072424723659377267313557252400480256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P04LogY) * q11EdgeS000G009082P04LogP6) / ((1 : Rat) - (q11EdgeS000G009082P04LogY ^ 2))))) + ((q11EdgeS000G009082P04LogUp - q11EdgeS000G009082P04LogDown) / q11EdgeS000G009082P04LogDown)) + ((q11EdgeS000G009082P04LogK : Rat) * L2.hi))) = N3.frac (1109660925781) 1099511627776 := root129_rup_cert (1109660925781 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G009082P04LogPositive.lo = N3.frac (1109660924291) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G009082P04LogPositive.hi = N3.frac (1109660925781) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109660924291 : Int) * 1099511627776 = (1109660924291 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P04LogY) * q11EdgeS000G009082P04LogP6) / ((1 : Rat) - (q11EdgeS000G009082P04LogY ^ 2))))) + ((q11EdgeS000G009082P04LogK : Rat) * L2.lo))) = q11EdgeS000G009082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109660925781 : Int) * 1099511627776 = (1109660925781 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G009082P04LogY * q11EdgeS000G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P04LogY) * q11EdgeS000G009082P04LogP6) / ((1 : Rat) - (q11EdgeS000G009082P04LogY ^ 2))))) + ((q11EdgeS000G009082P04LogUp - q11EdgeS000G009082P04LogDown) / q11EdgeS000G009082P04LogDown)) + ((q11EdgeS000G009082P04LogK : Rat) * L2.hi))) = q11EdgeS000G009082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G009082P04LogValue : QI := ⟨((1109660924291 : Rat) / 1099511627776), ((1109660925781 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082P04LogValue_exact : logI q11EdgeS000G009082P04LogArgument = q11EdgeS000G009082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082P04LogArgument q11EdgeS000G009082P04LogK q11EdgeS000G009082P04LogPositive q11EdgeS000G009082P04LogValue q11EdgeS000G009082P04LogK_exact q11EdgeS000G009082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P04LogArgument = N3.frac (4287157899540047787683904472033217499601321) (1562665922017164178753632733461558025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562665922017164178753632733461558025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562665922017164178753632733461558024999999 rfl
  have hInt7 : (0 : Int) * 1562665922017164178753632733461558025000000 < (4287157899540047787683904472033217499601321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4287157899540047787683904472033217499601320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P04LogPositive.lo = N3.frac (1109660924291) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G009082P04LogPositive.hi = N3.frac (1109660925781) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G009082P04LogValue.lo = N3.frac (1109660924291) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G009082P04LogValue.hi = N3.frac (1109660925781) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109660924291 : Int) * 1099511627776 = (1109660924291 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G009082P04LogPositive.lo = q11EdgeS000G009082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109660925781 : Int) * 1099511627776 = (1109660925781 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G009082P04LogPositive.hi = q11EdgeS000G009082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082P04AtanMagnitude : Rat := ((9041223827013372791 : Rat) / 91081725000000000)
def q11EdgeS000G009082P04AtanReduced : Rat := ((91081725000000000 : Rat) / 9041223827013372791)
def q11EdgeS000G009082P04AtanRatio : Rat := ((91081725000000000 : Rat) / 9041223827013372791)
def q11EdgeS000G009082P04AtanDown : Rat := ((2769133295 : Rat) / 274877906944)
def q11EdgeS000G009082P04AtanUp : Rat := ((11076533181 : Rat) / 1099511627776)
def q11EdgeS000G009082P04AtanIndex : Nat := 0
theorem q11EdgeS000G009082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082P04AtanArgument = q11EdgeS000G009082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082P04AtanArgument = N3.frac (9041223827013372791) (91081725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91081725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91081724999999999 rfl
  have hInt5 : (0 : Int) * 91081725000000000 ≤ (9041223827013372791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9041223827013372791 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082P04AtanMagnitude = N3.frac (9041223827013372791) (91081725000000000) := rfl
  have hInt8 : (91081725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91081725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9041223827013372791 : Int) * 91081725000000000 = (9041223827013372791 : Int) * 91081725000000000 := rfl
  have hBridge11 : q11EdgeS000G009082P04AtanArgument = q11EdgeS000G009082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082P04AtanMagnitude = q11EdgeS000G009082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G009082P04AtanMagnitude = N3.frac (9041223827013372791) (91081725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91081725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91081724999999999 rfl
  have hInt5 : (1 : Int) * 91081725000000000 < (9041223827013372791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8950142102013372790 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (91081725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9041223827013372791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9041223827013372791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 91081725000000000 * (9041223827013372791 : Int) = (91081725000000000 : Int) * 1 * (9041223827013372791 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082P04AtanMagnitude) = N3.frac (91081725000000000) (9041223827013372791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082P04AtanReduced = N3.frac (91081725000000000) (9041223827013372791) := rfl
  have hInt14 : (9041223827013372791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9041223827013372791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (91081725000000000 : Int) * 9041223827013372791 = (91081725000000000 : Int) * 9041223827013372791 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082P04AtanMagnitude) = q11EdgeS000G009082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082P04AtanIndex_exact : atIdx q11EdgeS000G009082P04AtanReduced = q11EdgeS000G009082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G009082P04AtanReduced = N3.frac (91081725000000000) (9041223827013372791) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9041223827013372791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9041223827013372790 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (91081725000000000 : Int) * 8 < (1 : Int) * 9041223827013372791 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8312570027013372790 rfl
  have hBridge13 : q11EdgeS000G009082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082P04AtanIndex]
theorem q11EdgeS000G009082P04AtanRatio_exact : (q11EdgeS000G009082P04AtanReduced - (q11EdgeS000G009082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082P04AtanReduced * ((q11EdgeS000G009082P04AtanIndex : Rat) / 4)) = q11EdgeS000G009082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G009082P04AtanReduced = N3.frac (91081725000000000) (9041223827013372791) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9041223827013372791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9041223827013372791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((91081725000000000 : Int) * 1 - (0 : Int) * 9041223827013372791) * (9041223827013372791 : Int) = (91081725000000000 : Int) * 9041223827013372791 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082P04AtanReduced - ((q11EdgeS000G009082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (91081725000000000) (9041223827013372791) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9041223827013372791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91081725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9041223827013372791 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082P04AtanReduced * ((q11EdgeS000G009082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082P04AtanReduced * ((q11EdgeS000G009082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9041223827013372791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9041223827013372791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (91081725000000000 : Int) * 1 * (9041223827013372791 : Int) = (91081725000000000 : Int) * 9041223827013372791 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P04AtanReduced - ((q11EdgeS000G009082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P04AtanReduced * ((q11EdgeS000G009082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (91081725000000000) (9041223827013372791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082P04AtanRatio = N3.frac (91081725000000000) (9041223827013372791) := rfl
  have hInt35 : (9041223827013372791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9041223827013372791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (91081725000000000 : Int) * 9041223827013372791 = (91081725000000000 : Int) * 9041223827013372791 := rfl
  have hBridge38 : ((q11EdgeS000G009082P04AtanReduced - ((q11EdgeS000G009082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P04AtanReduced * ((q11EdgeS000G009082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082P04AtanDown_exact : rdn q11EdgeS000G009082P04AtanRatio = q11EdgeS000G009082P04AtanDown := by
  have hBridge1 : q11EdgeS000G009082P04AtanRatio = N3.frac (91081725000000000) (9041223827013372791) := rfl
  have hInt2 : 0 < (9041223827013372791 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11076533180 : Int) * 9041223827013372791 ≤ (91081725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7675789576779294620 rfl
  have hInt4 : (91081725000000000 : Int) * 1099511627776 < ((11076533180 : Int)+1) * 9041223827013372791 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1365434250234078170 rfl
  have hBridge5 : (rdn q11EdgeS000G009082P04AtanRatio) = N3.frac (11076533180) 1099511627776 := root129_rdn_cert (11076533180 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P04AtanDown = N3.frac (2769133295) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11076533180 : Int) * 274877906944 = (2769133295 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082P04AtanRatio) = q11EdgeS000G009082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082P04AtanUp_exact : rup q11EdgeS000G009082P04AtanRatio = q11EdgeS000G009082P04AtanUp := by
  have hBridge1 : q11EdgeS000G009082P04AtanRatio = N3.frac (91081725000000000) (9041223827013372791) := rfl
  have hInt2 : 0 < (9041223827013372791 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11076533181 : Int)-1) * 9041223827013372791 < (91081725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7675789576779294619 rfl
  have hInt4 : (91081725000000000 : Int) * 1099511627776 ≤ (11076533181 : Int) * 9041223827013372791 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1365434250234078171 rfl
  have hBridge5 : (rup q11EdgeS000G009082P04AtanRatio) = N3.frac (11076533181) 1099511627776 := root129_rup_cert (11076533181 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P04AtanUp = N3.frac (11076533181) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11076533181 : Int) * 1099511627776 = (11076533181 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082P04AtanRatio) = q11EdgeS000G009082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082P04AtanH0 : Rat := ((1706541664659659523005691338406051376897220848053553563771512729314642426896425807825349227188432282064589961656676193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS000G009082P04AtanH1 : Rat := ((7528426553887108083727589423717899953766562379773833002094949407878721978581223572248582224831 : Rat) / (693 * 2 ^ 304))
def q11EdgeS000G009082P04AtanH2 : Rat := ((298910220687436832293253752616683472948666259806020368821979072313332133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G009082P04AtanH3 : Rat := ((565145477355944146260406145265058251219509511679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G009082P04AtanH4 : Rat := ((831067488092208259597271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G009082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P04AtanP1 : Rat := ((7668099205477557025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G009082P04AtanP2 : Rat := ((58799745425045541312717390962126850625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G009082P04AtanP3 : Rat := ((450882281176074333924784991225175000280351439582094390625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G009082P04AtanP4 : Rat := ((3457410062050164065813207881097673289809783329218322328427814193581062890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G009082P04AtanP5 : Rat := ((26511763349816974206619568783576462842343692738704793660647168504341724328195910943509775390625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G009082P04AtanP6 : Rat := ((203294831478540555642127649623400468353155355081439198930707556207461336734975357243721471429927598347090087890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G009082P04AtanH6_exact : hsum (-q11EdgeS000G009082P04AtanDown ^ 2) 6 0 = q11EdgeS000G009082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G009082P04AtanDown = N3.frac (2769133295) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2769133295 : Int) * (2769133295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7668099205477557025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P04AtanDown ^ 2) = (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) := pow_two q11EdgeS000G009082P04AtanDown
  have hBridge8 : (q11EdgeS000G009082P04AtanDown ^ 2) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P04AtanDown ^ 2)) = N3.frac (-7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082P04AtanH5_exact : hsum (-q11EdgeS000G009082P04AtanDown ^ 2) 5 1 = q11EdgeS000G009082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G009082P04AtanDown = N3.frac (2769133295) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2769133295 : Int) * (2769133295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7668099205477557025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P04AtanDown ^ 2) = (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) := pow_two q11EdgeS000G009082P04AtanDown
  have hBridge8 : (q11EdgeS000G009082P04AtanDown ^ 2) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P04AtanDown ^ 2)) = N3.frac (-7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7668099205477557025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH6)) = q11EdgeS000G009082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P04AtanDown ^ 2) 5 0 q11EdgeS000G009082P04AtanH6 q11EdgeS000G009082P04AtanH5 q11EdgeS000G009082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2ab75c7266b33a74 : q11EdgeS000G009082P04AtanH4 = N3.frac (831067488092208259597271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P04AtanH4_exact : hsum (-q11EdgeS000G009082P04AtanDown ^ 2) 4 2 = q11EdgeS000G009082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G009082P04AtanDown = N3.frac (2769133295) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2769133295 : Int) * (2769133295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7668099205477557025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P04AtanDown ^ 2) = (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) := pow_two q11EdgeS000G009082P04AtanDown
  have hBridge8 : (q11EdgeS000G009082P04AtanDown ^ 2) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P04AtanDown ^ 2)) = N3.frac (-7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P04AtanH4 = N3.frac (831067488092208259597271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2ab75c7266b33a74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7668099205477557025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-7668099205477557025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH5) = N3.frac (-7668099205477557025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-7668099205477557025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831067488092208259597271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH5)) = N3.frac (831067488092208259597271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831067488092208259597271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831067488092208259597271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH5)) = q11EdgeS000G009082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P04AtanDown ^ 2) 4 1 q11EdgeS000G009082P04AtanH5 q11EdgeS000G009082P04AtanH4 q11EdgeS000G009082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4d131e47dc584d76 : q11EdgeS000G009082P04AtanH3 = N3.frac (565145477355944146260406145265058251219509511679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P04AtanH3_exact : hsum (-q11EdgeS000G009082P04AtanDown ^ 2) 3 3 = q11EdgeS000G009082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G009082P04AtanDown = N3.frac (2769133295) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2769133295 : Int) * (2769133295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7668099205477557025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P04AtanDown ^ 2) = (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) := pow_two q11EdgeS000G009082P04AtanDown
  have hBridge8 : (q11EdgeS000G009082P04AtanDown ^ 2) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P04AtanDown ^ 2)) = N3.frac (-7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P04AtanH3 = N3.frac (565145477355944146260406145265058251219509511679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4d131e47dc584d76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P04AtanH4 = N3.frac (831067488092208259597271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2ab75c7266b33a74
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7668099205477557025 : Int) * (831067488092208259597271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-6372707945138091239299805277403255436878775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH4) = N3.frac (-6372707945138091239299805277403255436878775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-6372707945138091239299805277403255436878775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565145477355944146260406145265058251219509511679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH4)) = N3.frac (565145477355944146260406145265058251219509511679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565145477355944146260406145265058251219509511679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565145477355944146260406145265058251219509511679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH4)) = q11EdgeS000G009082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P04AtanDown ^ 2) 3 2 q11EdgeS000G009082P04AtanH4 q11EdgeS000G009082P04AtanH3 q11EdgeS000G009082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_21a0f3ae0fd261e4 : q11EdgeS000G009082P04AtanH2 = N3.frac (298910220687436832293253752616683472948666259806020368821979072313332133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P04AtanH2_exact : hsum (-q11EdgeS000G009082P04AtanDown ^ 2) 2 4 = q11EdgeS000G009082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G009082P04AtanDown = N3.frac (2769133295) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2769133295 : Int) * (2769133295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7668099205477557025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P04AtanDown ^ 2) = (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) := pow_two q11EdgeS000G009082P04AtanDown
  have hBridge8 : (q11EdgeS000G009082P04AtanDown ^ 2) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P04AtanDown ^ 2)) = N3.frac (-7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P04AtanH2 = N3.frac (298910220687436832293253752616683472948666259806020368821979072313332133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_21a0f3ae0fd261e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P04AtanH3 = N3.frac (565145477355944146260406145265058251219509511679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4d131e47dc584d76
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7668099205477557025 : Int) * (565145477355944146260406145265058251219509511679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-4333591585892350002822133638038392124479510221899769699551625994975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH3) = N3.frac (-4333591585892350002822133638038392124479510221899769699551625994975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-4333591585892350002822133638038392124479510221899769699551625994975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298910220687436832293253752616683472948666259806020368821979072313332133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH3)) = N3.frac (298910220687436832293253752616683472948666259806020368821979072313332133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298910220687436832293253752616683472948666259806020368821979072313332133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298910220687436832293253752616683472948666259806020368821979072313332133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH3)) = q11EdgeS000G009082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P04AtanDown ^ 2) 2 3 q11EdgeS000G009082P04AtanH3 q11EdgeS000G009082P04AtanH2 q11EdgeS000G009082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_693fada5e6cb8e27 : q11EdgeS000G009082P04AtanH1 = N3.frac (7528426553887108083727589423717899953766562379773833002094949407878721978581223572248582224831) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P04AtanH1_exact : hsum (-q11EdgeS000G009082P04AtanDown ^ 2) 1 5 = q11EdgeS000G009082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G009082P04AtanDown = N3.frac (2769133295) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2769133295 : Int) * (2769133295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7668099205477557025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P04AtanDown ^ 2) = (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) := pow_two q11EdgeS000G009082P04AtanDown
  have hBridge8 : (q11EdgeS000G009082P04AtanDown ^ 2) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P04AtanDown ^ 2)) = N3.frac (-7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P04AtanH1 = N3.frac (7528426553887108083727589423717899953766562379773833002094949407878721978581223572248582224831) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_693fada5e6cb8e27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P04AtanH2 = N3.frac (298910220687436832293253752616683472948666259806020368821979072313332133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_21a0f3ae0fd261e4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7668099205477557025 : Int) * (298910220687436832293253752616683472948666259806020368821979072313332133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-458414645152491120585840643161729479664803215467380256225692935071305344068893805254476865 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH2) = N3.frac (-458414645152491120585840643161729479664803215467380256225692935071305344068893805254476865) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-458414645152491120585840643161729479664803215467380256225692935071305344068893805254476865 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7528426553887108083727589423717899953766562379773833002094949407878721978581223572248582224831 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH2)) = N3.frac (7528426553887108083727589423717899953766562379773833002094949407878721978581223572248582224831) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7528426553887108083727589423717899953766562379773833002094949407878721978581223572248582224831 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7528426553887108083727589423717899953766562379773833002094949407878721978581223572248582224831 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH2)) = q11EdgeS000G009082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P04AtanDown ^ 2) 1 4 q11EdgeS000G009082P04AtanH2 q11EdgeS000G009082P04AtanH1 q11EdgeS000G009082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4192022803d784cd : q11EdgeS000G009082P04AtanH0 = N3.frac (1706541664659659523005691338406051376897220848053553563771512729314642426896425807825349227188432282064589961656676193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P04AtanH0_exact : hsum (-q11EdgeS000G009082P04AtanDown ^ 2) 0 6 = q11EdgeS000G009082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G009082P04AtanDown = N3.frac (2769133295) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2769133295 : Int) * (2769133295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7668099205477557025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P04AtanDown ^ 2) = (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) := pow_two q11EdgeS000G009082P04AtanDown
  have hBridge8 : (q11EdgeS000G009082P04AtanDown ^ 2) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P04AtanDown ^ 2)) = N3.frac (-7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P04AtanH0 = N3.frac (1706541664659659523005691338406051376897220848053553563771512729314642426896425807825349227188432282064589961656676193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4192022803d784cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P04AtanH1 = N3.frac (7528426553887108083727589423717899953766562379773833002094949407878721978581223572248582224831) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_693fada5e6cb8e27
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7668099205477557025 : Int) * (7528426553887108083727589423717899953766562379773833002094949407878721978581223572248582224831 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-57728721676357876144585931418896035295359098481095033997728756750397331547126781531179976270626627847113173487775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH1) = N3.frac (-57728721676357876144585931418896035295359098481095033997728756750397331547126781531179976270626627847113173487775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-57728721676357876144585931418896035295359098481095033997728756750397331547126781531179976270626627847113173487775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706541664659659523005691338406051376897220848053553563771512729314642426896425807825349227188432282064589961656676193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH1)) = N3.frac (1706541664659659523005691338406051376897220848053553563771512729314642426896425807825349227188432282064589961656676193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706541664659659523005691338406051376897220848053553563771512729314642426896425807825349227188432282064589961656676193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706541664659659523005691338406051376897220848053553563771512729314642426896425807825349227188432282064589961656676193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P04AtanDown ^ 2)) * q11EdgeS000G009082P04AtanH1)) = q11EdgeS000G009082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P04AtanDown ^ 2) 0 5 q11EdgeS000G009082P04AtanH1 q11EdgeS000G009082P04AtanH0 q11EdgeS000G009082P04AtanH1_exact hBridge33
theorem q11EdgeS000G009082P04AtanP0_exact : (q11EdgeS000G009082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G009082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0acb3be13272d2c6 : q11EdgeS000G009082P04AtanP1 = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P04AtanP1_exact : (q11EdgeS000G009082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G009082P04AtanP1 = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0acb3be13272d2c6
  have hBridge2 : q11EdgeS000G009082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P04AtanDown = N3.frac (2769133295) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2769133295 : Int) * (2769133295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7668099205477557025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P04AtanDown ^ 2) = (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) := pow_two q11EdgeS000G009082P04AtanDown
  have hBridge10 : (q11EdgeS000G009082P04AtanDown ^ 2) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7668099205477557025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7668099205477557025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P04AtanP0 * (q11EdgeS000G009082P04AtanDown ^ 2)) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7668099205477557025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (7668099205477557025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P04AtanP0 * (q11EdgeS000G009082P04AtanDown ^ 2)) = q11EdgeS000G009082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P04AtanDown ^ 2) 0 q11EdgeS000G009082P04AtanP0 q11EdgeS000G009082P04AtanP1 q11EdgeS000G009082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f26826880b9f4126 : q11EdgeS000G009082P04AtanP2 = N3.frac (58799745425045541312717390962126850625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P04AtanP2_exact : (q11EdgeS000G009082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G009082P04AtanP2 = N3.frac (58799745425045541312717390962126850625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f26826880b9f4126
  have hBridge2 : q11EdgeS000G009082P04AtanP1 = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0acb3be13272d2c6
  have hBridge3 : q11EdgeS000G009082P04AtanDown = N3.frac (2769133295) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2769133295 : Int) * (2769133295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7668099205477557025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P04AtanDown ^ 2) = (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) := pow_two q11EdgeS000G009082P04AtanDown
  have hBridge10 : (q11EdgeS000G009082P04AtanDown ^ 2) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7668099205477557025 : Int) * (7668099205477557025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (58799745425045541312717390962126850625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P04AtanP1 * (q11EdgeS000G009082P04AtanDown ^ 2)) = N3.frac (58799745425045541312717390962126850625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58799745425045541312717390962126850625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (58799745425045541312717390962126850625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P04AtanP1 * (q11EdgeS000G009082P04AtanDown ^ 2)) = q11EdgeS000G009082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P04AtanDown ^ 2) 1 q11EdgeS000G009082P04AtanP1 q11EdgeS000G009082P04AtanP2 q11EdgeS000G009082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8dc0a29e917a1bd2 : q11EdgeS000G009082P04AtanP3 = N3.frac (450882281176074333924784991225175000280351439582094390625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P04AtanP3_exact : (q11EdgeS000G009082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G009082P04AtanP3 = N3.frac (450882281176074333924784991225175000280351439582094390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8dc0a29e917a1bd2
  have hBridge2 : q11EdgeS000G009082P04AtanP2 = N3.frac (58799745425045541312717390962126850625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f26826880b9f4126
  have hBridge3 : q11EdgeS000G009082P04AtanDown = N3.frac (2769133295) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2769133295 : Int) * (2769133295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7668099205477557025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P04AtanDown ^ 2) = (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) := pow_two q11EdgeS000G009082P04AtanDown
  have hBridge10 : (q11EdgeS000G009082P04AtanDown ^ 2) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58799745425045541312717390962126850625 : Int) * (7668099205477557025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (450882281176074333924784991225175000280351439582094390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P04AtanP2 * (q11EdgeS000G009082P04AtanDown ^ 2)) = N3.frac (450882281176074333924784991225175000280351439582094390625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (450882281176074333924784991225175000280351439582094390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (450882281176074333924784991225175000280351439582094390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P04AtanP2 * (q11EdgeS000G009082P04AtanDown ^ 2)) = q11EdgeS000G009082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P04AtanDown ^ 2) 2 q11EdgeS000G009082P04AtanP2 q11EdgeS000G009082P04AtanP3 q11EdgeS000G009082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f551beefbd3cc79d : q11EdgeS000G009082P04AtanP4 = N3.frac (3457410062050164065813207881097673289809783329218322328427814193581062890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P04AtanP4_exact : (q11EdgeS000G009082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G009082P04AtanP4 = N3.frac (3457410062050164065813207881097673289809783329218322328427814193581062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f551beefbd3cc79d
  have hBridge2 : q11EdgeS000G009082P04AtanP3 = N3.frac (450882281176074333924784991225175000280351439582094390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8dc0a29e917a1bd2
  have hBridge3 : q11EdgeS000G009082P04AtanDown = N3.frac (2769133295) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2769133295 : Int) * (2769133295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7668099205477557025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P04AtanDown ^ 2) = (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) := pow_two q11EdgeS000G009082P04AtanDown
  have hBridge10 : (q11EdgeS000G009082P04AtanDown ^ 2) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (450882281176074333924784991225175000280351439582094390625 : Int) * (7668099205477557025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (3457410062050164065813207881097673289809783329218322328427814193581062890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P04AtanP3 * (q11EdgeS000G009082P04AtanDown ^ 2)) = N3.frac (3457410062050164065813207881097673289809783329218322328427814193581062890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3457410062050164065813207881097673289809783329218322328427814193581062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (3457410062050164065813207881097673289809783329218322328427814193581062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P04AtanP3 * (q11EdgeS000G009082P04AtanDown ^ 2)) = q11EdgeS000G009082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P04AtanDown ^ 2) 3 q11EdgeS000G009082P04AtanP3 q11EdgeS000G009082P04AtanP4 q11EdgeS000G009082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_58d53aaacbc7dae3 : q11EdgeS000G009082P04AtanP5 = N3.frac (26511763349816974206619568783576462842343692738704793660647168504341724328195910943509775390625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P04AtanP5_exact : (q11EdgeS000G009082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G009082P04AtanP5 = N3.frac (26511763349816974206619568783576462842343692738704793660647168504341724328195910943509775390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_58d53aaacbc7dae3
  have hBridge2 : q11EdgeS000G009082P04AtanP4 = N3.frac (3457410062050164065813207881097673289809783329218322328427814193581062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f551beefbd3cc79d
  have hBridge3 : q11EdgeS000G009082P04AtanDown = N3.frac (2769133295) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2769133295 : Int) * (2769133295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7668099205477557025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P04AtanDown ^ 2) = (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) := pow_two q11EdgeS000G009082P04AtanDown
  have hBridge10 : (q11EdgeS000G009082P04AtanDown ^ 2) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3457410062050164065813207881097673289809783329218322328427814193581062890625 : Int) * (7668099205477557025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (26511763349816974206619568783576462842343692738704793660647168504341724328195910943509775390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P04AtanP4 * (q11EdgeS000G009082P04AtanDown ^ 2)) = N3.frac (26511763349816974206619568783576462842343692738704793660647168504341724328195910943509775390625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26511763349816974206619568783576462842343692738704793660647168504341724328195910943509775390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (26511763349816974206619568783576462842343692738704793660647168504341724328195910943509775390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P04AtanP4 * (q11EdgeS000G009082P04AtanDown ^ 2)) = q11EdgeS000G009082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P04AtanDown ^ 2) 4 q11EdgeS000G009082P04AtanP4 q11EdgeS000G009082P04AtanP5 q11EdgeS000G009082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b6f33388744a5a99 : q11EdgeS000G009082P04AtanP6 = N3.frac (203294831478540555642127649623400468353155355081439198930707556207461336734975357243721471429927598347090087890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P04AtanP6_exact : (q11EdgeS000G009082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G009082P04AtanP6 = N3.frac (203294831478540555642127649623400468353155355081439198930707556207461336734975357243721471429927598347090087890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b6f33388744a5a99
  have hBridge2 : q11EdgeS000G009082P04AtanP5 = N3.frac (26511763349816974206619568783576462842343692738704793660647168504341724328195910943509775390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_58d53aaacbc7dae3
  have hBridge3 : q11EdgeS000G009082P04AtanDown = N3.frac (2769133295) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2769133295 : Int) * (2769133295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (7668099205477557025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P04AtanDown ^ 2) = (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanDown) := pow_two q11EdgeS000G009082P04AtanDown
  have hBridge10 : (q11EdgeS000G009082P04AtanDown ^ 2) = N3.frac (7668099205477557025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26511763349816974206619568783576462842343692738704793660647168504341724328195910943509775390625 : Int) * (7668099205477557025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (203294831478540555642127649623400468353155355081439198930707556207461336734975357243721471429927598347090087890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P04AtanP5 * (q11EdgeS000G009082P04AtanDown ^ 2)) = N3.frac (203294831478540555642127649623400468353155355081439198930707556207461336734975357243721471429927598347090087890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203294831478540555642127649623400468353155355081439198930707556207461336734975357243721471429927598347090087890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (203294831478540555642127649623400468353155355081439198930707556207461336734975357243721471429927598347090087890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P04AtanP5 * (q11EdgeS000G009082P04AtanDown ^ 2)) = q11EdgeS000G009082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P04AtanDown ^ 2) 5 q11EdgeS000G009082P04AtanP5 q11EdgeS000G009082P04AtanP6 q11EdgeS000G009082P04AtanP5_exact hBridge19
def q11EdgeS000G009082P04AtanSeries : QI := ⟨((4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205 : Rat) / (9009 * 2 ^ 494)), ((4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G009082P04AtanShifted : QI := ⟨((4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205 : Rat) / (9009 * 2 ^ 494)), ((4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G009082P04AtanPositive : QI := ⟨((68583596595439997051671183187301307976646319228214555653084520195079487258304153411366503126979977678622397855147499191540702614729049511362582273381128883789434789813 : Rat) / (859165191650390625 * 2 ^ 494)), ((68583596595479963421929835778312631238610951624345998931293994075841198662457355662490877137877919756640610977840135602856439048493750968295282286006245279039527510091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G009082P04AtanValue : QI := ⟨((1716032667681 : Rat) / 1099511627776), ((1716032667683 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_33ce14b76d6dc1f2 : q11EdgeS000G009082P04AtanSeries.lo = N3.frac (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d6020491d5fb359 : q11EdgeS000G009082P04AtanSeries.hi = N3.frac (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P04AtanSeries_exact : atser q11EdgeS000G009082P04AtanRatio = q11EdgeS000G009082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082P04AtanRatio q11EdgeS000G009082P04AtanDown q11EdgeS000G009082P04AtanUp q11EdgeS000G009082P04AtanH0 q11EdgeS000G009082P04AtanP6 q11EdgeS000G009082P04AtanSeries
    q11EdgeS000G009082P04AtanDown_exact q11EdgeS000G009082P04AtanUp_exact q11EdgeS000G009082P04AtanH0_exact q11EdgeS000G009082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P04AtanDown = N3.frac (2769133295) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G009082P04AtanUp = N3.frac (11076533181) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082P04AtanH0 = N3.frac (1706541664659659523005691338406051376897220848053553563771512729314642426896425807825349227188432282064589961656676193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4192022803d784cd
  have hBridge7 : q11EdgeS000G009082P04AtanP6 = N3.frac (203294831478540555642127649623400468353155355081439198930707556207461336734975357243721471429927598347090087890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b6f33388744a5a99
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (2769133295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2769133295 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (2769133295 : Int) * (1706541664659659523005691338406051376897220848053553563771512729314642426896425807825349227188432282064589961656676193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (4725641342913788028518878359673309097246688043313231116505601671261498875338496220946446090010007071117887403346275405070145935 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanH0) = N3.frac (4725641342913788028518878359673309097246688043313231116505601671261498875338496220946446090010007071117887403346275405070145935) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2769133295 : Int) * (203294831478540555642127649623400468353155355081439198930707556207461336734975357243721471429927598347090087890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (562950486548640730636415779212252448035316312063560722277150691802165114978026852748108556243003772022314128742406005859375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanP6) = N3.frac (562950486548640730636415779212252448035316312063560722277150691802165114978026852748108556243003772022314128742406005859375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (562950486548640730636415779212252448035316312063560722277150691802165114978026852748108556243003772022314128742406005859375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (562950486548640730636415779212252448035316312063560722277150691802165114978026852748108556243003772022314128742406005859375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanP6) / (13 : Rat)) = N3.frac (562950486548640730636415779212252448035316312063560722277150691802165114978026852748108556243003772022314128742406005859375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((4725641342913788028518878359673309097246688043313231116505601671261498875338496220946446090010007071117887403346275405070145935 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (562950486548640730636415779212252448035316312063560722277150691802165114978026852748108556243003772022314128742406005859375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanH0) - ((q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanP6) / (13 : Rat))) = N3.frac (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((4725641342913788028518878359673309097246688043313231116505601671261498875338496220946446090010007071117887403346275405070145935 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (562950486548640730636415779212252448035316312063560722277150691802165114978026852748108556243003772022314128742406005859375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (4641771739870547812824179964191771725989033022530160727926008129837741261553790691065241515820187059310717337264705865972170605887144130738062051504955 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanH0) + ((q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanP6) / (13 : Rat))) = N3.frac (4641771739870547812824179964191771725989033022530160727926008129837741261553790691065241515820187059310717337264705865972170605887144130738062051504955) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11076533181 : Int) * 274877906944 - (2769133295 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G009082P04AtanUp - q11EdgeS000G009082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((4641771739870547812824179964191771725989033022530160727926008129837741261553790691065241515820187059310717337264705865972170605887144130738062051504955 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanH0) + ((q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P04AtanUp - q11EdgeS000G009082P04AtanDown)) = N3.frac (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082P04AtanSeries.lo = N3.frac (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33ce14b76d6dc1f2
  have hBridge52 : q11EdgeS000G009082P04AtanSeries.hi = N3.frac (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d6020491d5fb359
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanH0) - ((q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanP6) / (13 : Rat))) = q11EdgeS000G009082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanH0) + ((q11EdgeS000G009082P04AtanDown * q11EdgeS000G009082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P04AtanUp - q11EdgeS000G009082P04AtanDown)) = q11EdgeS000G009082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_293d7fec07c71fed : q11EdgeS000G009082P04AtanShifted.lo = N3.frac (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7ba5fbafd8110f0 : q11EdgeS000G009082P04AtanShifted.hi = N3.frac (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P04AtanShifted_exact : atanS q11EdgeS000G009082P04AtanReduced = q11EdgeS000G009082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082P04AtanReduced q11EdgeS000G009082P04AtanRatio q11EdgeS000G009082P04AtanIndex q11EdgeS000G009082P04AtanSeries q11EdgeS000G009082P04AtanShifted
    q11EdgeS000G009082P04AtanIndex_exact q11EdgeS000G009082P04AtanRatio_exact q11EdgeS000G009082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P04AtanSeries.lo = N3.frac (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33ce14b76d6dc1f2
  have hBridge5 : q11EdgeS000G009082P04AtanSeries.hi = N3.frac (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d6020491d5fb359
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082P04AtanSeries.lo) = N3.frac (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082P04AtanSeries.hi) = N3.frac (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082P04AtanShifted.lo = N3.frac (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_293d7fec07c71fed
  have hBridge17 : q11EdgeS000G009082P04AtanShifted.hi = N3.frac (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d7ba5fbafd8110f0
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082P04AtanSeries.lo) = q11EdgeS000G009082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082P04AtanSeries.hi) = q11EdgeS000G009082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_939c28a17dc383cb : q11EdgeS000G009082P04AtanPositive.lo = N3.frac (68583596595439997051671183187301307976646319228214555653084520195079487258304153411366503126979977678622397855147499191540702614729049511362582273381128883789434789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e322131097a8549 : q11EdgeS000G009082P04AtanPositive.hi = N3.frac (68583596595479963421929835778312631238610951624345998931293994075841198662457355662490877137877919756640610977840135602856439048493750968295282286006245279039527510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P04AtanPositive_exact : atanP q11EdgeS000G009082P04AtanMagnitude = q11EdgeS000G009082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082P04AtanMagnitude q11EdgeS000G009082P04AtanReduced q11EdgeS000G009082P04AtanShifted q11EdgeS000G009082P04AtanPositive
    q11EdgeS000G009082P04AtanReduced_exact q11EdgeS000G009082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P04AtanMagnitude = N3.frac (9041223827013372791) (91081725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91081725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91081724999999999 rfl
  have hInt7 : (1 : Int) * 91081725000000000 < (9041223827013372791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8950142102013372790 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082P04AtanShifted.lo = N3.frac (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_293d7fec07c71fed
  have hBridge24 : q11EdgeS000G009082P04AtanShifted.hi = N3.frac (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d7ba5fbafd8110f0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (4641771740289625577123643802717138649845867124929645849105659227762601754636566969248512036859908990567056278841468077629825133695349777206682175402811 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68583596595439997051671183187301307976646319228214555653084520195079487258304153411366503126979977678622397855147499191540702614729049511362582273381128883789434789813 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P04AtanShifted.hi) = N3.frac (68583596595439997051671183187301307976646319228214555653084520195079487258304153411366503126979977678622397855147499191540702614729049511362582273381128883789434789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (4641771739870547812824179183942397369572980360457890739744115152889332741458629614934382678019337699765499428386246913168942582959761693763337930411205 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68583596595479963421929835778312631238610951624345998931293994075841198662457355662490877137877919756640610977840135602856439048493750968295282286006245279039527510091 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P04AtanShifted.lo) = N3.frac (68583596595479963421929835778312631238610951624345998931293994075841198662457355662490877137877919756640610977840135602856439048493750968295282286006245279039527510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082P04AtanPositive.lo = N3.frac (68583596595439997051671183187301307976646319228214555653084520195079487258304153411366503126979977678622397855147499191540702614729049511362582273381128883789434789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_939c28a17dc383cb
  have hBridge46 : q11EdgeS000G009082P04AtanPositive.hi = N3.frac (68583596595479963421929835778312631238610951624345998931293994075841198662457355662490877137877919756640610977840135602856439048493750968295282286006245279039527510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2e322131097a8549
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68583596595439997051671183187301307976646319228214555653084520195079487258304153411366503126979977678622397855147499191540702614729049511362582273381128883789434789813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68583596595439997051671183187301307976646319228214555653084520195079487258304153411366503126979977678622397855147499191540702614729049511362582273381128883789434789813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P04AtanShifted.hi) = q11EdgeS000G009082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68583596595479963421929835778312631238610951624345998931293994075841198662457355662490877137877919756640610977840135602856439048493750968295282286006245279039527510091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68583596595479963421929835778312631238610951624345998931293994075841198662457355662490877137877919756640610977840135602856439048493750968295282286006245279039527510091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P04AtanShifted.lo) = q11EdgeS000G009082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082P04AtanValue_exact : atanI q11EdgeS000G009082P04AtanArgument = q11EdgeS000G009082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082P04AtanArgument q11EdgeS000G009082P04AtanMagnitude q11EdgeS000G009082P04AtanPositive q11EdgeS000G009082P04AtanValue
    q11EdgeS000G009082P04AtanMagnitude_exact q11EdgeS000G009082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P04AtanArgument = N3.frac (9041223827013372791) (91081725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91081725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91081724999999999 rfl
  have hInt7 : (0 : Int) * 91081725000000000 ≤ (9041223827013372791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9041223827013372791 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P04AtanPositive.lo = N3.frac (68583596595439997051671183187301307976646319228214555653084520195079487258304153411366503126979977678622397855147499191540702614729049511362582273381128883789434789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_939c28a17dc383cb
  have hBridge10 : q11EdgeS000G009082P04AtanPositive.hi = N3.frac (68583596595479963421929835778312631238610951624345998931293994075841198662457355662490877137877919756640610977840135602856439048493750968295282286006245279039527510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2e322131097a8549
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1716032667681 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68583596595439997051671183187301307976646319228214555653084520195079487258304153411366503126979977678622397855147499191540702614729049511362582273381128883789434789813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 275618396006229755584794125174849054581127650331668896028830895239303495896045296545797284438424851629700754839114143803368991803473923876585942171384978296052645888 rfl
  have hInt13 : (68583596595439997051671183187301307976646319228214555653084520195079487258304153411366503126979977678622397855147499191540702614729049511362582273381128883789434789813 : Int) * 1099511627776 < ((1716032667681 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43667870181801229638972720629835518521183123392275714069737020744237218371334061690428949094466261348649800530274561271298335403344507579755239363428615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G009082P04AtanPositive.lo) = N3.frac (1716032667681) 1099511627776 := root129_rdn_cert (1716032667681 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1716032667683 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68583596595479963421929835778312631238610951624345998931293994075841198662457355662490877137877919756640610977840135602856439048493750968295282286006245279039527510091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 275618637588194852367305180631515090763320688036543271128016011792795645373933260997308515903237358014864204417870901517771279407243384382239239466226466087675887615 rfl
  have hInt17 : (68583596595479963421929835778312631238610951624345998931293994075841198662457355662490877137877919756640610977840135602856439048493750968295282286006245279039527510091 : Int) * 1099511627776 ≤ (1716032667683 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43667869940219264542190209574378852485000930354570839694637835627683726221856173725977437863001448842264637080695804513583933115740738119249586066133773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G009082P04AtanPositive.hi) = N3.frac (1716032667683) 1099511627776 := root129_rup_cert (1716032667683 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082P04AtanValue.lo = N3.frac (1716032667681) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G009082P04AtanValue.hi = N3.frac (1716032667683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716032667681 : Int) * 1099511627776 = (1716032667681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082P04AtanPositive.lo) = q11EdgeS000G009082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716032667683 : Int) * 1099511627776 = (1716032667683 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082P04AtanPositive.hi) = q11EdgeS000G009082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082P04 : EV := ⟨⟨((-436751728007 : Rat) / 549755813888), ((-873503454779 : Rat) / 1099511627776)⟩, ⟨((1109660924291 : Rat) / 2199023255552), ((1109660925781 : Rat) / 2199023255552)⟩, ⟨((1716032667681 : Rat) / 1099511627776), ((1716032667683 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G009082P04AtU_exact : edge q11EdgeS000G009082P04U q11EdgeS000G009082Y = q11EdgeS000G009082P04 := by
  refine q11Edge082_exact q11EdgeS000G009082P04U q11EdgeS000G009082Y q11EdgeS000G009082P04LogArgument q11EdgeS000G009082P04AtanArgument q11EdgeS000G009082P04LogValue q11EdgeS000G009082P04AtanValue q11EdgeS000G009082P04
    q11EdgeS000G009082P04LogArgument_exact q11EdgeS000G009082P04AtanArgument_exact q11EdgeS000G009082P04LogValue_exact q11EdgeS000G009082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P04U = N3.frac (2070440256386062369139) (1250066367045031805000) := rfl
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
  have hInt18 : (0 : Int) * 1250066367045031805000 ≤ (2070440256386062369139 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070440256386062369139 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082P04LogValue.lo = N3.frac (1109660924291) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G009082P04LogValue.hi = N3.frac (1109660925781) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109660924291 : Int) * (2199023255552 : Int) = (1109660924291 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P04LogValue.lo) = N3.frac (1109660924291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109660925781 : Int) * (2199023255552 : Int) = (1109660925781 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P04LogValue.hi) = N3.frac (1109660925781) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082P04AtanValue.lo = N3.frac (1716032667681) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G009082P04AtanValue.hi = N3.frac (1716032667683) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109660924291 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089362331261 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089362331261) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2070440256386062369139 : Int) * (-1089362331261 : Int) * (2748925012115427206018482831360000 : Int) = (-2255459624433343445273405781354279 : Int) * 1250066367045031805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2255459624433343445273405781354279) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (1716032667681 : Int) * (4295195331430355009403879424 : Int) = (111851626112752580021953125 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082P04AtanValue.lo) = N3.frac (111851626112752580021953125) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2255459624433343445273405781354279 : Int) * 4295195331430355009403879424 + (111851626112752580021953125 : Int) * 2748925012115427206018482831360000) * (2748925012115427206018482831360000 : Int) = (-2183874583721181794059355781354279 : Int) * 2748925012115427206018482831360000 * 4295195331430355009403879424 := rfl
  have hBridge57 : ((q11EdgeS000G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P04AtanValue.lo)) = N3.frac (-2183874583721181794059355781354279) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109660925781 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089362329771 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089362329771) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2070440256386062369139 : Int) * (-1089362329771 : Int) * (2748925012115427206018482831360000 : Int) = (-2255459621348387463258172851337169 : Int) * 1250066367045031805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2255459621348387463258172851337169) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (1716032667683 : Int) * (4295195331430355009403879424 : Int) = (111851626112882940740859375 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082P04AtanValue.hi) = N3.frac (111851626112882940740859375) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2255459621348387463258172851337169 : Int) * 4295195331430355009403879424 + (111851626112882940740859375 : Int) * 2748925012115427206018482831360000) * (2748925012115427206018482831360000 : Int) = (-2183874580636142381184022851337169 : Int) * 2748925012115427206018482831360000 * 4295195331430355009403879424 := rfl
  have hBridge77 : ((q11EdgeS000G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P04AtanValue.hi)) = N3.frac (-2183874580636142381184022851337169) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748925012115427206018482831360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-873503456014 : Int) * 2748925012115427206018482831360000 ≤ (-2183874583721181794059355781354279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241499826566452035124286766186496 rfl
  have hInt80 : (-2183874583721181794059355781354279 : Int) * 1099511627776 < ((-873503456014 : Int)+1) * 2748925012115427206018482831360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507425185548975170894196065173503 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P04AtanValue.lo))) = N3.frac (-873503456014) 1099511627776 := root129_rdn_cert (-873503456014 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748925012115427206018482831360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-873503454779 : Int)-1) * 2748925012115427206018482831360000 < (-2183874580636142381184022851337169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104741479801922249364580499193855 rfl
  have hInt84 : (-2183874580636142381184022851337169 : Int) * 1099511627776 ≤ (-873503454779 : Int) * 2748925012115427206018482831360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2644183532313504956653902332166144 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P04AtanValue.hi))) = N3.frac (-873503454779) 1099511627776 := root129_rup_cert (-873503454779 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082P04.g.lo = N3.frac (-436751728007) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-873503456014 : Int) * 549755813888 = (-436751728007 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P04AtanValue.lo))) = q11EdgeS000G009082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082P04.g.hi = N3.frac (-873503454779) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-873503454779 : Int) * 1099511627776 = (-873503454779 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P04AtanValue.hi))) = q11EdgeS000G009082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082P04.l.lo = N3.frac (1109660924291) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109660924291 : Int) * 2199023255552 = (1109660924291 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P04LogValue.lo) = q11EdgeS000G009082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082P04.l.hi = N3.frac (1109660925781) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109660925781 : Int) * 2199023255552 = (1109660925781 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P04LogValue.hi) = q11EdgeS000G009082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082P04.a.lo = N3.frac (1716032667681) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1716032667681 : Int) * 1099511627776 = (1716032667681 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G009082P04AtanValue.lo = q11EdgeS000G009082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082P04.a.hi = N3.frac (1716032667683) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1716032667683 : Int) * 1099511627776 = (1716032667683 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G009082P04AtanValue.hi = q11EdgeS000G009082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082P04_exact : edge (q11EdgeS000G009082X - pinnedEdge 4) q11EdgeS000G009082Y = q11EdgeS000G009082P04 := by
  rw [q11EdgeS000G009082P04U_exact]
  exact q11EdgeS000G009082P04AtU_exact

end Li2Lean.P0.Q11Data
end
