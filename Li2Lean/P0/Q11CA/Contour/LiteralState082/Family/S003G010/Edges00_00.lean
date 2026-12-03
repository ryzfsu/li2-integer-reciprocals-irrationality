/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G010.Coordinates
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
def q11EdgeS003G010082P00U : Rat := ((672463381766283253959 : Rat) / 316027281943320205000)
def q11EdgeS003G010082P00LogArgument : Rat := ((457987443328722731809247826055993289173681 : Rat) / 99873242932482800886878219161242025000000)
def q11EdgeS003G010082P00AtanArgument : Rat := ((672463381766283253959 : Rat) / 76029228012500000000)
theorem q11EdgeS003G010082P00U_exact : q11EdgeS003G010082X - pinnedEdge 0 = q11EdgeS003G010082P00U := by
  have hBridge1 : q11EdgeS003G010082X = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751470202252113305209 : Int) * 32 - (8 : Int) * 316027281943320205000) * (316027281943320205000 : Int) = (672463381766283253959 : Int) * 316027281943320205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G010082X - pinnedEdge 0) = N3.frac (672463381766283253959) (316027281943320205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G010082P00U = N3.frac (672463381766283253959) (316027281943320205000) := rfl
  have hInt9 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (672463381766283253959 : Int) * 316027281943320205000 = (672463381766283253959 : Int) * 316027281943320205000 := rfl
  have hBridge12 : (q11EdgeS003G010082X - pinnedEdge 0) = q11EdgeS003G010082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G010082P00LogArgument_exact : q11EdgeS003G010082P00U ^ 2 + q11EdgeS003G010082Y ^ 2 = q11EdgeS003G010082P00LogArgument := by
  have hBridge1 : q11EdgeS003G010082P00U = N3.frac (672463381766283253959) (316027281943320205000) := rfl
  have hInt2 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (672463381766283253959 : Int) * (672463381766283253959 : Int) * (99873242932482800886878219161242025000000 : Int) = (452206999816546017109091576055993289173681 : Int) * 316027281943320205000 * 316027281943320205000 := rfl
  have hBridge6 : (q11EdgeS003G010082P00U * q11EdgeS003G010082P00U) = N3.frac (452206999816546017109091576055993289173681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P00U ^ 2) = (q11EdgeS003G010082P00U * q11EdgeS003G010082P00U) := pow_two q11EdgeS003G010082P00U
  have hBridge8 : (q11EdgeS003G010082P00U ^ 2) = N3.frac (452206999816546017109091576055993289173681) (99873242932482800886878219161242025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt10 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15205845602500000 : Int) * (15205845602500000 : Int) * (3994929717299312035475128766449681 : Int) = (231217740487068588006250000000000 : Int) * 63205456388664041 * 63205456388664041 := rfl
  have hBridge14 : (q11EdgeS003G010082Y * q11EdgeS003G010082Y) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G010082Y ^ 2) = (q11EdgeS003G010082Y * q11EdgeS003G010082Y) := pow_two q11EdgeS003G010082Y
  have hBridge16 : (q11EdgeS003G010082Y ^ 2) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := hBridge15.trans hBridge14
  have hInt17 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((452206999816546017109091576055993289173681 : Int) * 3994929717299312035475128766449681 + (231217740487068588006250000000000 : Int) * 99873242932482800886878219161242025000000) * (99873242932482800886878219161242025000000 : Int) = (457987443328722731809247826055993289173681 : Int) * 99873242932482800886878219161242025000000 * 3994929717299312035475128766449681 := rfl
  have hBridge21 : ((q11EdgeS003G010082P00U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = N3.frac (457987443328722731809247826055993289173681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G010082P00LogArgument = N3.frac (457987443328722731809247826055993289173681) (99873242932482800886878219161242025000000) := rfl
  have hInt23 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (457987443328722731809247826055993289173681 : Int) * 99873242932482800886878219161242025000000 = (457987443328722731809247826055993289173681 : Int) * 99873242932482800886878219161242025000000 := rfl
  have hBridge26 : ((q11EdgeS003G010082P00U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = q11EdgeS003G010082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G010082P00AtanArgument_exact : q11EdgeS003G010082P00U / q11EdgeS003G010082Y = q11EdgeS003G010082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G010082P00U = N3.frac (672463381766283253959) (316027281943320205000) := rfl
  have hBridge2 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15205845602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (672463381766283253959 : Int) * 63205456388664041 * (76029228012500000000 : Int) = (672463381766283253959 : Int) * 316027281943320205000 * (15205845602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G010082P00U / q11EdgeS003G010082Y) = N3.frac (672463381766283253959) (76029228012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G010082P00AtanArgument = N3.frac (672463381766283253959) (76029228012500000000) := rfl
  have hInt10 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (672463381766283253959 : Int) * 76029228012500000000 = (672463381766283253959 : Int) * 76029228012500000000 := rfl
  have hBridge13 : (q11EdgeS003G010082P00U / q11EdgeS003G010082Y) = q11EdgeS003G010082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G010082P00LogK : Int := 2
def q11EdgeS003G010082P00LogDown : Rat := ((1260504076291 : Rat) / 1099511627776)
def q11EdgeS003G010082P00LogUp : Rat := ((315126019073 : Rat) / 274877906944)
def q11EdgeS003G010082P00LogY : Rat := ((160992448515 : Rat) / 2360015704067)
theorem q11EdgeS003G010082P00LogK_exact : logRed q11EdgeS003G010082P00LogArgument = q11EdgeS003G010082P00LogK := by
  have hBridge1 : q11EdgeS003G010082P00LogArgument = N3.frac (457987443328722731809247826055993289173681) (99873242932482800886878219161242025000000) := rfl
  have hInt2 : (99873242932482800886878219161242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16761596461306370995500929186829935496721 : Int) * 457987443328722731809247826055993289173681 + (-76863436932863740551598252789491504733695 : Int) * 99873242932482800886878219161242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G010082P00LogArgument.num = (457987443328722731809247826055993289173681 : Int) ∧ q11EdgeS003G010082P00LogArgument.den = (99873242932482800886878219161242025000000 : Nat) := N3.canonical hInt2 (16761596461306370995500929186829935496721) (-76863436932863740551598252789491504733695) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 457987443328722731809247826055993289173681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (457987443328722731809247826055993289173681 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 457987443328722731809247826055993289173681 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99873242932482800886878219161242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99873242932482800886878219161242025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99873242932482800886878219161242025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (399492971729931203547512876644968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (457987443328722731809247826055993289173681 : Int) * 1 * (399492971729931203547512876644968100000000 : Int) = (457987443328722731809247826055993289173681 : Int) * 99873242932482800886878219161242025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G010082P00LogArgument / pow2z (2 : Int)) = N3.frac (457987443328722731809247826055993289173681) (399492971729931203547512876644968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (399492971729931203547512876644968100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399492971729931203547512876644968099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (457987443328722731809247826055993289173681 : Int) * 3 ≤ (4 : Int) * 399492971729931203547512876644968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224009556933556618762308028411892532478957 rfl
  have hBridge42 : (q11EdgeS003G010082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (399492971729931203547512876644968100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399492971729931203547512876644968099999999 rfl
  have hInt45 : (2 : Int) * 399492971729931203547512876644968100000000 ≤ (457987443328722731809247826055993289173681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574976386526305788332717724878043667521043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G010082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G010082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G010082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 457987443328722731809247826055993289173681 : Int) - (Nat.log2 99873242932482800886878219161242025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G010082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G010082P00LogDown_exact : rdn (q11EdgeS003G010082P00LogArgument / pow2z q11EdgeS003G010082P00LogK) = q11EdgeS003G010082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G010082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P00LogArgument = N3.frac (457987443328722731809247826055993289173681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (399492971729931203547512876644968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (457987443328722731809247826055993289173681 : Int) * 1 * (399492971729931203547512876644968100000000 : Int) = (457987443328722731809247826055993289173681 : Int) * 99873242932482800886878219161242025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P00LogArgument / pow2z q11EdgeS003G010082P00LogK) = N3.frac (457987443328722731809247826055993289173681) (399492971729931203547512876644968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (399492971729931203547512876644968100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1260504076291 : Int) * 399492971729931203547512876644968100000000 ≤ (457987443328722731809247826055993289173681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148974661923949851220745456224957187763456 rfl
  have hInt18 : (457987443328722731809247826055993289173681 : Int) * 1099511627776 < ((1260504076291 : Int)+1) * 399492971729931203547512876644968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250518309805981352326767420420010912236543 rfl
  have hBridge19 : (rdn (q11EdgeS003G010082P00LogArgument / pow2z q11EdgeS003G010082P00LogK)) = N3.frac (1260504076291) 1099511627776 := root129_rdn_cert (1260504076291 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P00LogDown = N3.frac (1260504076291) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1260504076291 : Int) * 1099511627776 = (1260504076291 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G010082P00LogArgument / pow2z q11EdgeS003G010082P00LogK)) = q11EdgeS003G010082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P00LogUp_exact : rup (q11EdgeS003G010082P00LogArgument / pow2z q11EdgeS003G010082P00LogK) = q11EdgeS003G010082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G010082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P00LogArgument = N3.frac (457987443328722731809247826055993289173681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (399492971729931203547512876644968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (457987443328722731809247826055993289173681 : Int) * 1 * (399492971729931203547512876644968100000000 : Int) = (457987443328722731809247826055993289173681 : Int) * 99873242932482800886878219161242025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P00LogArgument / pow2z q11EdgeS003G010082P00LogK) = N3.frac (457987443328722731809247826055993289173681) (399492971729931203547512876644968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (399492971729931203547512876644968100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1260504076292 : Int)-1) * 399492971729931203547512876644968100000000 < (457987443328722731809247826055993289173681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148974661923949851220745456224957187763455 rfl
  have hInt18 : (457987443328722731809247826055993289173681 : Int) * 1099511627776 ≤ (1260504076292 : Int) * 399492971729931203547512876644968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250518309805981352326767420420010912236544 rfl
  have hBridge19 : (rup (q11EdgeS003G010082P00LogArgument / pow2z q11EdgeS003G010082P00LogK)) = N3.frac (1260504076292) 1099511627776 := root129_rup_cert (1260504076292 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P00LogUp = N3.frac (315126019073) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1260504076292 : Int) * 274877906944 = (315126019073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G010082P00LogArgument / pow2z q11EdgeS003G010082P00LogK)) = q11EdgeS003G010082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P00LogY_exact : logCoordinate q11EdgeS003G010082P00LogDown = q11EdgeS003G010082P00LogY := by
  have hBridge1 : q11EdgeS003G010082P00LogDown = N3.frac (1260504076291) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1260504076291 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (160992448515 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G010082P00LogDown - (1 : Rat)) = N3.frac (160992448515) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1260504076291 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2360015704067 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G010082P00LogDown + (1 : Rat)) = N3.frac (2360015704067) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (160992448515 : Int) * 1099511627776 * (2360015704067 : Int) = (160992448515 : Int) * 1099511627776 * (2360015704067 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G010082P00LogDown - (1 : Rat)) / (q11EdgeS003G010082P00LogDown + (1 : Rat))) = N3.frac (160992448515) (2360015704067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G010082P00LogDown = ((q11EdgeS003G010082P00LogDown - (1 : Rat)) / (q11EdgeS003G010082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G010082P00LogDown = N3.frac (160992448515) (2360015704067) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G010082P00LogY = N3.frac (160992448515) (2360015704067) := rfl
  have hInt23 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160992448515 : Int) * 2360015704067 = (160992448515 : Int) * 2360015704067 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G010082P00LogDown = q11EdgeS003G010082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G010082P00LogH0 : Rat := ((59049556710940554522582124456717259822779918690164434093674747006987524141366800802158801007163301638134536189638159654857764 : Rat) / 58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939)
def q11EdgeS003G010082P00LogH1 : Rat := ((10615165515120757678575560012754645560515390288673165162841049752732176499304146113482881540416738891 : Rat) / 31756533024802966747336427283155295562532103329487624313642602645955623019114118670758968475446857153)
def q11EdgeS003G010082P00LogH2 : Rat := ((1906902309393556382372938250225288452443238848177344373881335527335946413984 : Rat) / 9502810015143481156966096522192465363162718685057265171317079879186919259295)
def q11EdgeS003G010082P00LogH3 : Rat := ((48924819054206220135321255496204293218141728054433 : Rat) / 341233968254838620494483583879372156410227020350331)
def q11EdgeS003G010082P00LogH4 : Rat := ((61499682474181129255092404 : Rat) / 551397738220842914313708411)
def q11EdgeS003G010082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P00LogP1 : Rat := ((25918568478854925705225 : Rat) / 5569674123442857720340489)
def q11EdgeS003G010082P00LogP2 : Rat := ((671772191993092137353684107756554463592300625 : Rat) / 31021269841348965499498507625397468764566092759121)
def q11EdgeS003G010082P00LogP3 : Rat := ((17411373560363437179955081646324088769029248840027467948708333265625 : Rat) / 172778363911699657399383573130772097512049430637404821296674179621580350169)
def q11EdgeS003G010082P00LogP4 : Rat := ((451277877935203843936146623252709955151341387264921828132759623638767481913698780375390625 : Rat) / 962319182569786871131406887368342289773700100893564373140684928665321909670124808204817226528692641)
def q11EdgeS003G010082P00LogP5 : Rat := ((11696476582255915133994036927355071063415676041181532186888070308215798281664607195549510822462371970312978515625 : Rat) / 5359804249651625057198511323948624457256047444211294306864640340298806174348023385097592806920182295376299193217566548641449)
def q11EdgeS003G010082P00LogP6 : Rat := ((303155929258522954611713827712670723168759206274898127551646801551891053771149627884259990584970863512162129877115451390190976806640625 : Rat) / 29852363036003718537448927251404558297442460181740525865463103900283289194033600190098614824622860719329682594519817867315251022203304218216658328561)
theorem q11EdgeS003G010082P00LogH6_exact : hsum (q11EdgeS003G010082P00LogY ^ 2) 6 0 = q11EdgeS003G010082P00LogH6 := by
  have hBridge1 : q11EdgeS003G010082P00LogY = N3.frac (160992448515) (2360015704067) := rfl
  have hInt2 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160992448515 : Int) * (160992448515 : Int) * (5569674123442857720340489 : Int) = (25918568478854925705225 : Int) * 2360015704067 * 2360015704067 := rfl
  have hBridge6 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) = N3.frac (25918568478854925705225) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P00LogY ^ 2) = (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) := pow_two q11EdgeS003G010082P00LogY
  have hBridge8 : (q11EdgeS003G010082P00LogY ^ 2) = N3.frac (25918568478854925705225) (5569674123442857720340489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G010082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G010082P00LogH5_exact : hsum (q11EdgeS003G010082P00LogY ^ 2) 5 1 = q11EdgeS003G010082P00LogH5 := by
  have hBridge1 : q11EdgeS003G010082P00LogY = N3.frac (160992448515) (2360015704067) := rfl
  have hInt2 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160992448515 : Int) * (160992448515 : Int) * (5569674123442857720340489 : Int) = (25918568478854925705225 : Int) * 2360015704067 * 2360015704067 := rfl
  have hBridge6 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) = N3.frac (25918568478854925705225) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P00LogY ^ 2) = (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) := pow_two q11EdgeS003G010082P00LogY
  have hBridge8 : (q11EdgeS003G010082P00LogY ^ 2) = N3.frac (25918568478854925705225) (5569674123442857720340489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25918568478854925705225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5569674123442857720340489 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH6)) = q11EdgeS003G010082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P00LogY ^ 2) 5 0 q11EdgeS003G010082P00LogH6 q11EdgeS003G010082P00LogH5 q11EdgeS003G010082P00LogH6_exact hBridge32
theorem q11EdgeS003G010082P00LogH4_exact : hsum (q11EdgeS003G010082P00LogY ^ 2) 4 2 = q11EdgeS003G010082P00LogH4 := by
  have hBridge1 : q11EdgeS003G010082P00LogY = N3.frac (160992448515) (2360015704067) := rfl
  have hInt2 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160992448515 : Int) * (160992448515 : Int) * (5569674123442857720340489 : Int) = (25918568478854925705225 : Int) * 2360015704067 * 2360015704067 := rfl
  have hBridge6 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) = N3.frac (25918568478854925705225) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P00LogY ^ 2) = (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) := pow_two q11EdgeS003G010082P00LogY
  have hBridge8 : (q11EdgeS003G010082P00LogY ^ 2) = N3.frac (25918568478854925705225) (5569674123442857720340489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P00LogH4 = N3.frac (61499682474181129255092404) (551397738220842914313708411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61266415357871434923745379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25918568478854925705225 : Int) * (1 : Int) * (61266415357871434923745379 : Int) = (25918568478854925705225 : Int) * 5569674123442857720340489 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH5) = N3.frac (25918568478854925705225) (61266415357871434923745379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61266415357871434923745379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (551397738220842914313708411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61266415357871434923745379 + (25918568478854925705225 : Int) * 9) * (551397738220842914313708411 : Int) = (61499682474181129255092404 : Int) * 9 * 61266415357871434923745379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH5)) = N3.frac (61499682474181129255092404) (551397738220842914313708411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (551397738220842914313708411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (551397738220842914313708411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61499682474181129255092404 : Int) * 551397738220842914313708411 = (61499682474181129255092404 : Int) * 551397738220842914313708411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH5)) = q11EdgeS003G010082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P00LogY ^ 2) 4 1 q11EdgeS003G010082P00LogH5 q11EdgeS003G010082P00LogH4 q11EdgeS003G010082P00LogH5_exact hBridge32
theorem q11EdgeS003G010082P00LogH3_exact : hsum (q11EdgeS003G010082P00LogY ^ 2) 3 3 = q11EdgeS003G010082P00LogH3 := by
  have hBridge1 : q11EdgeS003G010082P00LogY = N3.frac (160992448515) (2360015704067) := rfl
  have hInt2 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160992448515 : Int) * (160992448515 : Int) * (5569674123442857720340489 : Int) = (25918568478854925705225 : Int) * 2360015704067 * 2360015704067 := rfl
  have hBridge6 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) = N3.frac (25918568478854925705225) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P00LogY ^ 2) = (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) := pow_two q11EdgeS003G010082P00LogY
  have hBridge8 : (q11EdgeS003G010082P00LogY ^ 2) = N3.frac (25918568478854925705225) (5569674123442857720340489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P00LogH3 = N3.frac (48924819054206220135321255496204293218141728054433) (341233968254838620494483583879372156410227020350331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P00LogH4 = N3.frac (61499682474181129255092404) (551397738220842914313708411) := rfl
  have hInt19 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (551397738220842914313708411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (341233968254838620494483583879372156410227020350331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25918568478854925705225 : Int) * (61499682474181129255092404 : Int) * (341233968254838620494483583879372156410227020350331 : Int) = (177109303514988636109314942008270873823582290100 : Int) * 5569674123442857720340489 * 551397738220842914313708411 := rfl
  have hBridge23 : ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH4) = N3.frac (177109303514988636109314942008270873823582290100) (341233968254838620494483583879372156410227020350331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (341233968254838620494483583879372156410227020350331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (341233968254838620494483583879372156410227020350331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 341233968254838620494483583879372156410227020350331 + (177109303514988636109314942008270873823582290100 : Int) * 7) * (341233968254838620494483583879372156410227020350331 : Int) = (48924819054206220135321255496204293218141728054433 : Int) * 7 * 341233968254838620494483583879372156410227020350331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH4)) = N3.frac (48924819054206220135321255496204293218141728054433) (341233968254838620494483583879372156410227020350331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (341233968254838620494483583879372156410227020350331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (341233968254838620494483583879372156410227020350331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48924819054206220135321255496204293218141728054433 : Int) * 341233968254838620494483583879372156410227020350331 = (48924819054206220135321255496204293218141728054433 : Int) * 341233968254838620494483583879372156410227020350331 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH4)) = q11EdgeS003G010082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P00LogY ^ 2) 3 2 q11EdgeS003G010082P00LogH4 q11EdgeS003G010082P00LogH3 q11EdgeS003G010082P00LogH4_exact hBridge32
theorem q11EdgeS003G010082P00LogH2_exact : hsum (q11EdgeS003G010082P00LogY ^ 2) 2 4 = q11EdgeS003G010082P00LogH2 := by
  have hBridge1 : q11EdgeS003G010082P00LogY = N3.frac (160992448515) (2360015704067) := rfl
  have hInt2 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160992448515 : Int) * (160992448515 : Int) * (5569674123442857720340489 : Int) = (25918568478854925705225 : Int) * 2360015704067 * 2360015704067 := rfl
  have hBridge6 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) = N3.frac (25918568478854925705225) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P00LogY ^ 2) = (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) := pow_two q11EdgeS003G010082P00LogY
  have hBridge8 : (q11EdgeS003G010082P00LogY ^ 2) = N3.frac (25918568478854925705225) (5569674123442857720340489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P00LogH2 = N3.frac (1906902309393556382372938250225288452443238848177344373881335527335946413984) (9502810015143481156966096522192465363162718685057265171317079879186919259295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P00LogH3 = N3.frac (48924819054206220135321255496204293218141728054433) (341233968254838620494483583879372156410227020350331) := rfl
  have hInt19 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (341233968254838620494483583879372156410227020350331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1900562003028696231393219304438493072632543737011453034263415975837383851859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25918568478854925705225 : Int) * (48924819054206220135321255496204293218141728054433 : Int) * (1900562003028696231393219304438493072632543737011453034263415975837383851859 : Int) = (1268061272972030195943789157359075962139022233178267923583910299712512425 : Int) * 5569674123442857720340489 * 341233968254838620494483583879372156410227020350331 := rfl
  have hBridge23 : ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH3) = N3.frac (1268061272972030195943789157359075962139022233178267923583910299712512425) (1900562003028696231393219304438493072632543737011453034263415975837383851859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1900562003028696231393219304438493072632543737011453034263415975837383851859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9502810015143481156966096522192465363162718685057265171317079879186919259295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1900562003028696231393219304438493072632543737011453034263415975837383851859 + (1268061272972030195943789157359075962139022233178267923583910299712512425 : Int) * 5) * (9502810015143481156966096522192465363162718685057265171317079879186919259295 : Int) = (1906902309393556382372938250225288452443238848177344373881335527335946413984 : Int) * 5 * 1900562003028696231393219304438493072632543737011453034263415975837383851859 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH3)) = N3.frac (1906902309393556382372938250225288452443238848177344373881335527335946413984) (9502810015143481156966096522192465363162718685057265171317079879186919259295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9502810015143481156966096522192465363162718685057265171317079879186919259295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9502810015143481156966096522192465363162718685057265171317079879186919259295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1906902309393556382372938250225288452443238848177344373881335527335946413984 : Int) * 9502810015143481156966096522192465363162718685057265171317079879186919259295 = (1906902309393556382372938250225288452443238848177344373881335527335946413984 : Int) * 9502810015143481156966096522192465363162718685057265171317079879186919259295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH3)) = q11EdgeS003G010082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P00LogY ^ 2) 2 3 q11EdgeS003G010082P00LogH3 q11EdgeS003G010082P00LogH2 q11EdgeS003G010082P00LogH3_exact hBridge32
theorem q11EdgeS003G010082P00LogH1_exact : hsum (q11EdgeS003G010082P00LogY ^ 2) 1 5 = q11EdgeS003G010082P00LogH1 := by
  have hBridge1 : q11EdgeS003G010082P00LogY = N3.frac (160992448515) (2360015704067) := rfl
  have hInt2 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160992448515 : Int) * (160992448515 : Int) * (5569674123442857720340489 : Int) = (25918568478854925705225 : Int) * 2360015704067 * 2360015704067 := rfl
  have hBridge6 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) = N3.frac (25918568478854925705225) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P00LogY ^ 2) = (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) := pow_two q11EdgeS003G010082P00LogY
  have hBridge8 : (q11EdgeS003G010082P00LogY ^ 2) = N3.frac (25918568478854925705225) (5569674123442857720340489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P00LogH1 = N3.frac (10615165515120757678575560012754645560515390288673165162841049752732176499304146113482881540416738891) (31756533024802966747336427283155295562532103329487624313642602645955623019114118670758968475446857153) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P00LogH2 = N3.frac (1906902309393556382372938250225288452443238848177344373881335527335946413984) (9502810015143481156966096522192465363162718685057265171317079879186919259295) := rfl
  have hInt19 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9502810015143481156966096522192465363162718685057265171317079879186919259295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10585511008267655582445475761051765187510701109829208104547534215318541006371372890252989491815619051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25918568478854925705225 : Int) * (1906902309393556382372938250225288452443238848177344373881335527335946413984 : Int) * (10585511008267655582445475761051765187510701109829208104547534215318541006371372890252989491815619051 : Int) = (9884835617700698710028083900960124334896392947985686097838512471211830977591074409964016200373280 : Int) * 5569674123442857720340489 * 9502810015143481156966096522192465363162718685057265171317079879186919259295 := rfl
  have hBridge23 : ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH2) = N3.frac (9884835617700698710028083900960124334896392947985686097838512471211830977591074409964016200373280) (10585511008267655582445475761051765187510701109829208104547534215318541006371372890252989491815619051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10585511008267655582445475761051765187510701109829208104547534215318541006371372890252989491815619051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31756533024802966747336427283155295562532103329487624313642602645955623019114118670758968475446857153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10585511008267655582445475761051765187510701109829208104547534215318541006371372890252989491815619051 + (9884835617700698710028083900960124334896392947985686097838512471211830977591074409964016200373280 : Int) * 3) * (31756533024802966747336427283155295562532103329487624313642602645955623019114118670758968475446857153 : Int) = (10615165515120757678575560012754645560515390288673165162841049752732176499304146113482881540416738891 : Int) * 3 * 10585511008267655582445475761051765187510701109829208104547534215318541006371372890252989491815619051 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH2)) = N3.frac (10615165515120757678575560012754645560515390288673165162841049752732176499304146113482881540416738891) (31756533024802966747336427283155295562532103329487624313642602645955623019114118670758968475446857153) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31756533024802966747336427283155295562532103329487624313642602645955623019114118670758968475446857153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31756533024802966747336427283155295562532103329487624313642602645955623019114118670758968475446857153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10615165515120757678575560012754645560515390288673165162841049752732176499304146113482881540416738891 : Int) * 31756533024802966747336427283155295562532103329487624313642602645955623019114118670758968475446857153 = (10615165515120757678575560012754645560515390288673165162841049752732176499304146113482881540416738891 : Int) * 31756533024802966747336427283155295562532103329487624313642602645955623019114118670758968475446857153 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH2)) = q11EdgeS003G010082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P00LogY ^ 2) 1 4 q11EdgeS003G010082P00LogH2 q11EdgeS003G010082P00LogH1 q11EdgeS003G010082P00LogH2_exact hBridge32
theorem q11EdgeS003G010082P00LogH0_exact : hsum (q11EdgeS003G010082P00LogY ^ 2) 0 6 = q11EdgeS003G010082P00LogH0 := by
  have hBridge1 : q11EdgeS003G010082P00LogY = N3.frac (160992448515) (2360015704067) := rfl
  have hInt2 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160992448515 : Int) * (160992448515 : Int) * (5569674123442857720340489 : Int) = (25918568478854925705225 : Int) * 2360015704067 * 2360015704067 := rfl
  have hBridge6 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) = N3.frac (25918568478854925705225) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P00LogY ^ 2) = (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) := pow_two q11EdgeS003G010082P00LogY
  have hBridge8 : (q11EdgeS003G010082P00LogY ^ 2) = N3.frac (25918568478854925705225) (5569674123442857720340489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P00LogH0 = N3.frac (59049556710940554522582124456717259822779918690164434093674747006987524141366800802158801007163301638134536189638159654857764) (58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P00LogH1 = N3.frac (10615165515120757678575560012754645560515390288673165162841049752732176499304146113482881540416738891) (31756533024802966747336427283155295562532103329487624313642602645955623019114118670758968475446857153) := rfl
  have hInt19 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31756533024802966747336427283155295562532103329487624313642602645955623019114118670758968475446857153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25918568478854925705225 : Int) * (10615165515120757678575560012754645560515390288673165162841049752732176499304146113482881540416738891 : Int) * (58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939 : Int) = (91709964772678893398499893282390792963396803840196718163703263700656223538543566085280131041296388995245064244927619801825 : Int) * 5569674123442857720340489 * 31756533024802966747336427283155295562532103329487624313642602645955623019114118670758968475446857153 := rfl
  have hBridge23 : ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH1) = N3.frac (91709964772678893398499893282390792963396803840196718163703263700656223538543566085280131041296388995245064244927619801825) (58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939 + (91709964772678893398499893282390792963396803840196718163703263700656223538543566085280131041296388995245064244927619801825 : Int) * 1) * (58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939 : Int) = (59049556710940554522582124456717259822779918690164434093674747006987524141366800802158801007163301638134536189638159654857764 : Int) * 1 * 58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH1)) = N3.frac (59049556710940554522582124456717259822779918690164434093674747006987524141366800802158801007163301638134536189638159654857764) (58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59049556710940554522582124456717259822779918690164434093674747006987524141366800802158801007163301638134536189638159654857764 : Int) * 58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939 = (59049556710940554522582124456717259822779918690164434093674747006987524141366800802158801007163301638134536189638159654857764 : Int) * 58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P00LogY ^ 2) * q11EdgeS003G010082P00LogH1)) = q11EdgeS003G010082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P00LogY ^ 2) 0 5 q11EdgeS003G010082P00LogH1 q11EdgeS003G010082P00LogH0 q11EdgeS003G010082P00LogH1_exact hBridge32
theorem q11EdgeS003G010082P00LogP0_exact : (q11EdgeS003G010082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P00LogP0 := by
  have hBridge1 : q11EdgeS003G010082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G010082P00LogP1_exact : (q11EdgeS003G010082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P00LogP1 := by
  have hBridge1 : q11EdgeS003G010082P00LogP1 = N3.frac (25918568478854925705225) (5569674123442857720340489) := rfl
  have hBridge2 : q11EdgeS003G010082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P00LogY = N3.frac (160992448515) (2360015704067) := rfl
  have hInt4 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (160992448515 : Int) * (160992448515 : Int) * (5569674123442857720340489 : Int) = (25918568478854925705225 : Int) * 2360015704067 * 2360015704067 := rfl
  have hBridge8 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) = N3.frac (25918568478854925705225) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P00LogY ^ 2) = (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) := pow_two q11EdgeS003G010082P00LogY
  have hBridge10 : (q11EdgeS003G010082P00LogY ^ 2) = N3.frac (25918568478854925705225) (5569674123442857720340489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (25918568478854925705225 : Int) * (5569674123442857720340489 : Int) = (25918568478854925705225 : Int) * 1 * 5569674123442857720340489 := rfl
  have hBridge15 : (q11EdgeS003G010082P00LogP0 * (q11EdgeS003G010082P00LogY ^ 2)) = N3.frac (25918568478854925705225) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25918568478854925705225 : Int) * 5569674123442857720340489 = (25918568478854925705225 : Int) * 5569674123442857720340489 := rfl
  have hBridge19 : (q11EdgeS003G010082P00LogP0 * (q11EdgeS003G010082P00LogY ^ 2)) = q11EdgeS003G010082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P00LogY ^ 2) 0 q11EdgeS003G010082P00LogP0 q11EdgeS003G010082P00LogP1 q11EdgeS003G010082P00LogP0_exact hBridge19
theorem q11EdgeS003G010082P00LogP2_exact : (q11EdgeS003G010082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P00LogP2 := by
  have hBridge1 : q11EdgeS003G010082P00LogP2 = N3.frac (671772191993092137353684107756554463592300625) (31021269841348965499498507625397468764566092759121) := rfl
  have hBridge2 : q11EdgeS003G010082P00LogP1 = N3.frac (25918568478854925705225) (5569674123442857720340489) := rfl
  have hBridge3 : q11EdgeS003G010082P00LogY = N3.frac (160992448515) (2360015704067) := rfl
  have hInt4 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (160992448515 : Int) * (160992448515 : Int) * (5569674123442857720340489 : Int) = (25918568478854925705225 : Int) * 2360015704067 * 2360015704067 := rfl
  have hBridge8 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) = N3.frac (25918568478854925705225) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P00LogY ^ 2) = (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) := pow_two q11EdgeS003G010082P00LogY
  have hBridge10 : (q11EdgeS003G010082P00LogY ^ 2) = N3.frac (25918568478854925705225) (5569674123442857720340489) := hBridge9.trans hBridge8
  have hInt11 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31021269841348965499498507625397468764566092759121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25918568478854925705225 : Int) * (25918568478854925705225 : Int) * (31021269841348965499498507625397468764566092759121 : Int) = (671772191993092137353684107756554463592300625 : Int) * 5569674123442857720340489 * 5569674123442857720340489 := rfl
  have hBridge15 : (q11EdgeS003G010082P00LogP1 * (q11EdgeS003G010082P00LogY ^ 2)) = N3.frac (671772191993092137353684107756554463592300625) (31021269841348965499498507625397468764566092759121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31021269841348965499498507625397468764566092759121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31021269841348965499498507625397468764566092759121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (671772191993092137353684107756554463592300625 : Int) * 31021269841348965499498507625397468764566092759121 = (671772191993092137353684107756554463592300625 : Int) * 31021269841348965499498507625397468764566092759121 := rfl
  have hBridge19 : (q11EdgeS003G010082P00LogP1 * (q11EdgeS003G010082P00LogY ^ 2)) = q11EdgeS003G010082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P00LogY ^ 2) 1 q11EdgeS003G010082P00LogP1 q11EdgeS003G010082P00LogP2 q11EdgeS003G010082P00LogP1_exact hBridge19
theorem q11EdgeS003G010082P00LogP3_exact : (q11EdgeS003G010082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P00LogP3 := by
  have hBridge1 : q11EdgeS003G010082P00LogP3 = N3.frac (17411373560363437179955081646324088769029248840027467948708333265625) (172778363911699657399383573130772097512049430637404821296674179621580350169) := rfl
  have hBridge2 : q11EdgeS003G010082P00LogP2 = N3.frac (671772191993092137353684107756554463592300625) (31021269841348965499498507625397468764566092759121) := rfl
  have hBridge3 : q11EdgeS003G010082P00LogY = N3.frac (160992448515) (2360015704067) := rfl
  have hInt4 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (160992448515 : Int) * (160992448515 : Int) * (5569674123442857720340489 : Int) = (25918568478854925705225 : Int) * 2360015704067 * 2360015704067 := rfl
  have hBridge8 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) = N3.frac (25918568478854925705225) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P00LogY ^ 2) = (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) := pow_two q11EdgeS003G010082P00LogY
  have hBridge10 : (q11EdgeS003G010082P00LogY ^ 2) = N3.frac (25918568478854925705225) (5569674123442857720340489) := hBridge9.trans hBridge8
  have hInt11 : (31021269841348965499498507625397468764566092759121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172778363911699657399383573130772097512049430637404821296674179621580350169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (671772191993092137353684107756554463592300625 : Int) * (25918568478854925705225 : Int) * (172778363911699657399383573130772097512049430637404821296674179621580350169 : Int) = (17411373560363437179955081646324088769029248840027467948708333265625 : Int) * 31021269841348965499498507625397468764566092759121 * 5569674123442857720340489 := rfl
  have hBridge15 : (q11EdgeS003G010082P00LogP2 * (q11EdgeS003G010082P00LogY ^ 2)) = N3.frac (17411373560363437179955081646324088769029248840027467948708333265625) (172778363911699657399383573130772097512049430637404821296674179621580350169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (172778363911699657399383573130772097512049430637404821296674179621580350169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (172778363911699657399383573130772097512049430637404821296674179621580350169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17411373560363437179955081646324088769029248840027467948708333265625 : Int) * 172778363911699657399383573130772097512049430637404821296674179621580350169 = (17411373560363437179955081646324088769029248840027467948708333265625 : Int) * 172778363911699657399383573130772097512049430637404821296674179621580350169 := rfl
  have hBridge19 : (q11EdgeS003G010082P00LogP2 * (q11EdgeS003G010082P00LogY ^ 2)) = q11EdgeS003G010082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P00LogY ^ 2) 2 q11EdgeS003G010082P00LogP2 q11EdgeS003G010082P00LogP3 q11EdgeS003G010082P00LogP2_exact hBridge19
theorem q11EdgeS003G010082P00LogP4_exact : (q11EdgeS003G010082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P00LogP4 := by
  have hBridge1 : q11EdgeS003G010082P00LogP4 = N3.frac (451277877935203843936146623252709955151341387264921828132759623638767481913698780375390625) (962319182569786871131406887368342289773700100893564373140684928665321909670124808204817226528692641) := rfl
  have hBridge2 : q11EdgeS003G010082P00LogP3 = N3.frac (17411373560363437179955081646324088769029248840027467948708333265625) (172778363911699657399383573130772097512049430637404821296674179621580350169) := rfl
  have hBridge3 : q11EdgeS003G010082P00LogY = N3.frac (160992448515) (2360015704067) := rfl
  have hInt4 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (160992448515 : Int) * (160992448515 : Int) * (5569674123442857720340489 : Int) = (25918568478854925705225 : Int) * 2360015704067 * 2360015704067 := rfl
  have hBridge8 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) = N3.frac (25918568478854925705225) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P00LogY ^ 2) = (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) := pow_two q11EdgeS003G010082P00LogY
  have hBridge10 : (q11EdgeS003G010082P00LogY ^ 2) = N3.frac (25918568478854925705225) (5569674123442857720340489) := hBridge9.trans hBridge8
  have hInt11 : (172778363911699657399383573130772097512049430637404821296674179621580350169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (962319182569786871131406887368342289773700100893564373140684928665321909670124808204817226528692641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17411373560363437179955081646324088769029248840027467948708333265625 : Int) * (25918568478854925705225 : Int) * (962319182569786871131406887368342289773700100893564373140684928665321909670124808204817226528692641 : Int) = (451277877935203843936146623252709955151341387264921828132759623638767481913698780375390625 : Int) * 172778363911699657399383573130772097512049430637404821296674179621580350169 * 5569674123442857720340489 := rfl
  have hBridge15 : (q11EdgeS003G010082P00LogP3 * (q11EdgeS003G010082P00LogY ^ 2)) = N3.frac (451277877935203843936146623252709955151341387264921828132759623638767481913698780375390625) (962319182569786871131406887368342289773700100893564373140684928665321909670124808204817226528692641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (962319182569786871131406887368342289773700100893564373140684928665321909670124808204817226528692641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (962319182569786871131406887368342289773700100893564373140684928665321909670124808204817226528692641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (451277877935203843936146623252709955151341387264921828132759623638767481913698780375390625 : Int) * 962319182569786871131406887368342289773700100893564373140684928665321909670124808204817226528692641 = (451277877935203843936146623252709955151341387264921828132759623638767481913698780375390625 : Int) * 962319182569786871131406887368342289773700100893564373140684928665321909670124808204817226528692641 := rfl
  have hBridge19 : (q11EdgeS003G010082P00LogP3 * (q11EdgeS003G010082P00LogY ^ 2)) = q11EdgeS003G010082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P00LogY ^ 2) 3 q11EdgeS003G010082P00LogP3 q11EdgeS003G010082P00LogP4 q11EdgeS003G010082P00LogP3_exact hBridge19
theorem q11EdgeS003G010082P00LogP5_exact : (q11EdgeS003G010082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P00LogP5 := by
  have hBridge1 : q11EdgeS003G010082P00LogP5 = N3.frac (11696476582255915133994036927355071063415676041181532186888070308215798281664607195549510822462371970312978515625) (5359804249651625057198511323948624457256047444211294306864640340298806174348023385097592806920182295376299193217566548641449) := rfl
  have hBridge2 : q11EdgeS003G010082P00LogP4 = N3.frac (451277877935203843936146623252709955151341387264921828132759623638767481913698780375390625) (962319182569786871131406887368342289773700100893564373140684928665321909670124808204817226528692641) := rfl
  have hBridge3 : q11EdgeS003G010082P00LogY = N3.frac (160992448515) (2360015704067) := rfl
  have hInt4 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (160992448515 : Int) * (160992448515 : Int) * (5569674123442857720340489 : Int) = (25918568478854925705225 : Int) * 2360015704067 * 2360015704067 := rfl
  have hBridge8 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) = N3.frac (25918568478854925705225) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P00LogY ^ 2) = (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) := pow_two q11EdgeS003G010082P00LogY
  have hBridge10 : (q11EdgeS003G010082P00LogY ^ 2) = N3.frac (25918568478854925705225) (5569674123442857720340489) := hBridge9.trans hBridge8
  have hInt11 : (962319182569786871131406887368342289773700100893564373140684928665321909670124808204817226528692641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5359804249651625057198511323948624457256047444211294306864640340298806174348023385097592806920182295376299193217566548641449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (451277877935203843936146623252709955151341387264921828132759623638767481913698780375390625 : Int) * (25918568478854925705225 : Int) * (5359804249651625057198511323948624457256047444211294306864640340298806174348023385097592806920182295376299193217566548641449 : Int) = (11696476582255915133994036927355071063415676041181532186888070308215798281664607195549510822462371970312978515625 : Int) * 962319182569786871131406887368342289773700100893564373140684928665321909670124808204817226528692641 * 5569674123442857720340489 := rfl
  have hBridge15 : (q11EdgeS003G010082P00LogP4 * (q11EdgeS003G010082P00LogY ^ 2)) = N3.frac (11696476582255915133994036927355071063415676041181532186888070308215798281664607195549510822462371970312978515625) (5359804249651625057198511323948624457256047444211294306864640340298806174348023385097592806920182295376299193217566548641449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5359804249651625057198511323948624457256047444211294306864640340298806174348023385097592806920182295376299193217566548641449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5359804249651625057198511323948624457256047444211294306864640340298806174348023385097592806920182295376299193217566548641449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11696476582255915133994036927355071063415676041181532186888070308215798281664607195549510822462371970312978515625 : Int) * 5359804249651625057198511323948624457256047444211294306864640340298806174348023385097592806920182295376299193217566548641449 = (11696476582255915133994036927355071063415676041181532186888070308215798281664607195549510822462371970312978515625 : Int) * 5359804249651625057198511323948624457256047444211294306864640340298806174348023385097592806920182295376299193217566548641449 := rfl
  have hBridge19 : (q11EdgeS003G010082P00LogP4 * (q11EdgeS003G010082P00LogY ^ 2)) = q11EdgeS003G010082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P00LogY ^ 2) 4 q11EdgeS003G010082P00LogP4 q11EdgeS003G010082P00LogP5 q11EdgeS003G010082P00LogP4_exact hBridge19
theorem q11EdgeS003G010082P00LogP6_exact : (q11EdgeS003G010082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P00LogP6 := by
  have hBridge1 : q11EdgeS003G010082P00LogP6 = N3.frac (303155929258522954611713827712670723168759206274898127551646801551891053771149627884259990584970863512162129877115451390190976806640625) (29852363036003718537448927251404558297442460181740525865463103900283289194033600190098614824622860719329682594519817867315251022203304218216658328561) := rfl
  have hBridge2 : q11EdgeS003G010082P00LogP5 = N3.frac (11696476582255915133994036927355071063415676041181532186888070308215798281664607195549510822462371970312978515625) (5359804249651625057198511323948624457256047444211294306864640340298806174348023385097592806920182295376299193217566548641449) := rfl
  have hBridge3 : q11EdgeS003G010082P00LogY = N3.frac (160992448515) (2360015704067) := rfl
  have hInt4 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (160992448515 : Int) * (160992448515 : Int) * (5569674123442857720340489 : Int) = (25918568478854925705225 : Int) * 2360015704067 * 2360015704067 := rfl
  have hBridge8 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) = N3.frac (25918568478854925705225) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P00LogY ^ 2) = (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) := pow_two q11EdgeS003G010082P00LogY
  have hBridge10 : (q11EdgeS003G010082P00LogY ^ 2) = N3.frac (25918568478854925705225) (5569674123442857720340489) := hBridge9.trans hBridge8
  have hInt11 : (5359804249651625057198511323948624457256047444211294306864640340298806174348023385097592806920182295376299193217566548641449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29852363036003718537448927251404558297442460181740525865463103900283289194033600190098614824622860719329682594519817867315251022203304218216658328561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11696476582255915133994036927355071063415676041181532186888070308215798281664607195549510822462371970312978515625 : Int) * (25918568478854925705225 : Int) * (29852363036003718537448927251404558297442460181740525865463103900283289194033600190098614824622860719329682594519817867315251022203304218216658328561 : Int) = (303155929258522954611713827712670723168759206274898127551646801551891053771149627884259990584970863512162129877115451390190976806640625 : Int) * 5359804249651625057198511323948624457256047444211294306864640340298806174348023385097592806920182295376299193217566548641449 * 5569674123442857720340489 := rfl
  have hBridge15 : (q11EdgeS003G010082P00LogP5 * (q11EdgeS003G010082P00LogY ^ 2)) = N3.frac (303155929258522954611713827712670723168759206274898127551646801551891053771149627884259990584970863512162129877115451390190976806640625) (29852363036003718537448927251404558297442460181740525865463103900283289194033600190098614824622860719329682594519817867315251022203304218216658328561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29852363036003718537448927251404558297442460181740525865463103900283289194033600190098614824622860719329682594519817867315251022203304218216658328561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29852363036003718537448927251404558297442460181740525865463103900283289194033600190098614824622860719329682594519817867315251022203304218216658328561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (303155929258522954611713827712670723168759206274898127551646801551891053771149627884259990584970863512162129877115451390190976806640625 : Int) * 29852363036003718537448927251404558297442460181740525865463103900283289194033600190098614824622860719329682594519817867315251022203304218216658328561 = (303155929258522954611713827712670723168759206274898127551646801551891053771149627884259990584970863512162129877115451390190976806640625 : Int) * 29852363036003718537448927251404558297442460181740525865463103900283289194033600190098614824622860719329682594519817867315251022203304218216658328561 := rfl
  have hBridge19 : (q11EdgeS003G010082P00LogP5 * (q11EdgeS003G010082P00LogY ^ 2)) = q11EdgeS003G010082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P00LogY ^ 2) 5 q11EdgeS003G010082P00LogP5 q11EdgeS003G010082P00LogP6 q11EdgeS003G010082P00LogP5_exact hBridge19
def q11EdgeS003G010082P00LogPositive : QI := ⟨((837245095101 : Rat) / 549755813888), ((1674490190203 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G010082P00LogPositive_exact : logPos q11EdgeS003G010082P00LogArgument q11EdgeS003G010082P00LogK = q11EdgeS003G010082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G010082P00LogArgument q11EdgeS003G010082P00LogK q11EdgeS003G010082P00LogDown q11EdgeS003G010082P00LogUp q11EdgeS003G010082P00LogY q11EdgeS003G010082P00LogH0 q11EdgeS003G010082P00LogP6 q11EdgeS003G010082P00LogPositive
    q11EdgeS003G010082P00LogDown_exact q11EdgeS003G010082P00LogUp_exact q11EdgeS003G010082P00LogY_exact q11EdgeS003G010082P00LogH0_exact q11EdgeS003G010082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P00LogDown = N3.frac (1260504076291) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082P00LogUp = N3.frac (315126019073) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G010082P00LogY = N3.frac (160992448515) (2360015704067) := rfl
  have hBridge7 : q11EdgeS003G010082P00LogH0 = N3.frac (59049556710940554522582124456717259822779918690164434093674747006987524141366800802158801007163301638134536189638159654857764) (58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939) := rfl
  have hBridge8 : q11EdgeS003G010082P00LogP6 = N3.frac (303155929258522954611713827712670723168759206274898127551646801551891053771149627884259990584970863512162129877115451390190976806640625) (29852363036003718537448927251404558297442460181740525865463103900283289194033600190098614824622860719329682594519817867315251022203304218216658328561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1260504076291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260504076290 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G010082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2360015704067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2360015704066 rfl
  have hInt15 : (0 : Int) * 2360015704067 ≤ (160992448515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160992448515 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G010082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (139141444198931664037185482336501737937300372115382610008413532163747192793848688802579637801036696906639333891048193283449241104814803913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160992448515 : Int) * (59049556710940554522582124456717259822779918690164434093674747006987524141366800802158801007163301638134536189638159654857764 : Int) * (139141444198931664037185482336501737937300372115382610008413532163747192793848688802579637801036696906639333891048193283449241104814803913 : Int) = (9506532718619669961202353076457375797930774083902183892710042394678089325576314259871811471999867985174789478153725694714038740418020460 : Int) * 2360015704067 * 58957846746167875629183624563434869029816521886324237375511043743286867917828257236073520876122005249139291125393232035055939 := rfl
  have hBridge21 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogH0) = N3.frac (9506532718619669961202353076457375797930774083902183892710042394678089325576314259871811471999867985174789478153725694714038740418020460) (139141444198931664037185482336501737937300372115382610008413532163747192793848688802579637801036696906639333891048193283449241104814803913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (139141444198931664037185482336501737937300372115382610008413532163747192793848688802579637801036696906639333891048193283449241104814803913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (139141444198931664037185482336501737937300372115382610008413532163747192793848688802579637801036696906639333891048193283449241104814803913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (9506532718619669961202353076457375797930774083902183892710042394678089325576314259871811471999867985174789478153725694714038740418020460 : Int) * (139141444198931664037185482336501737937300372115382610008413532163747192793848688802579637801036696906639333891048193283449241104814803913 : Int) = (19013065437239339922404706152914751595861548167804367785420084789356178651152628519743622943999735970349578956307451389428077480836040920 : Int) * 1 * 139141444198931664037185482336501737937300372115382610008413532163747192793848688802579637801036696906639333891048193283449241104814803913 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogH0)) = N3.frac (19013065437239339922404706152914751595861548167804367785420084789356178651152628519743622943999735970349578956307451389428077480836040920) (139141444198931664037185482336501737937300372115382610008413532163747192793848688802579637801036696906639333891048193283449241104814803913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (29852363036003718537448927251404558297442460181740525865463103900283289194033600190098614824622860719329682594519817867315251022203304218216658328561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (70452045568478001474187629553277391764991814471230979927887731670238240508011779928290367507493764368272518944597323239916608528211972454168377912426867829957587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160992448515 : Int) * (303155929258522954611713827712670723168759206274898127551646801551891053771149627884259990584970863512162129877115451390190976806640625 : Int) * (70452045568478001474187629553277391764991814471230979927887731670238240508011779928290367507493764368272518944597323239916608528211972454168377912426867829957587 : Int) = (48805815333169738895272020223945721612894284172643801736728400702307242575140903059518134913125306476756853770574252584646306009560649930419921875 : Int) * 2360015704067 * 29852363036003718537448927251404558297442460181740525865463103900283289194033600190098614824622860719329682594519817867315251022203304218216658328561 := rfl
  have hBridge31 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogP6) = N3.frac (48805815333169738895272020223945721612894284172643801736728400702307242575140903059518134913125306476756853770574252584646306009560649930419921875) (70452045568478001474187629553277391764991814471230979927887731670238240508011779928290367507493764368272518944597323239916608528211972454168377912426867829957587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2360015704067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (160992448515 : Int) * (160992448515 : Int) * (5569674123442857720340489 : Int) = (25918568478854925705225 : Int) * 2360015704067 * 2360015704067 := rfl
  have hBridge36 : (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) = N3.frac (25918568478854925705225) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G010082P00LogY ^ 2) = (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogY) := pow_two q11EdgeS003G010082P00LogY
  have hBridge38 : (q11EdgeS003G010082P00LogY ^ 2) = N3.frac (25918568478854925705225) (5569674123442857720340489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5569674123442857720340489 - (25918568478854925705225 : Int) * 1) * (5569674123442857720340489 : Int) = (5543755554964002794635264 : Int) * 1 * 5569674123442857720340489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G010082P00LogY ^ 2)) = N3.frac (5543755554964002794635264) (5569674123442857720340489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (70452045568478001474187629553277391764991814471230979927887731670238240508011779928290367507493764368272518944597323239916608528211972454168377912426867829957587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5569674123442857720340489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (70124195836685566766360531507786968737464123953577078968602565061832778580041219913119634117156392193198706334175282149250536942796555197668445393445745864998912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5543755554964002794635264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (48805815333169738895272020223945721612894284172643801736728400702307242575140903059518134913125306476756853770574252584646306009560649930419921875 : Int) * 5569674123442857720340489 * (70124195836685566766360531507786968737464123953577078968602565061832778580041219913119634117156392193198706334175282149250536942796555197668445393445745864998912 : Int) = (48805815333169738895272020223945721612894284172643801736728400702307242575140903059518134913125306476756853770574252584646306009560649930419921875 : Int) * 70452045568478001474187629553277391764991814471230979927887731670238240508011779928290367507493764368272518944597323239916608528211972454168377912426867829957587 * (5543755554964002794635264 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogP6) / ((1 : Rat) - (q11EdgeS003G010082P00LogY ^ 2))) = N3.frac (48805815333169738895272020223945721612894284172643801736728400702307242575140903059518134913125306476756853770574252584646306009560649930419921875) (70124195836685566766360531507786968737464123953577078968602565061832778580041219913119634117156392193198706334175282149250536942796555197668445393445745864998912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70124195836685566766360531507786968737464123953577078968602565061832778580041219913119634117156392193198706334175282149250536942796555197668445393445745864998912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (35062097918342783383180265753893484368732061976788539484301282530916389290020609956559817058578196096599353167087641074625268471398277598834222696722872932499456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (48805815333169738895272020223945721612894284172643801736728400702307242575140903059518134913125306476756853770574252584646306009560649930419921875 : Int) * (35062097918342783383180265753893484368732061976788539484301282530916389290020609956559817058578196096599353167087641074625268471398277598834222696722872932499456 : Int) = (48805815333169738895272020223945721612894284172643801736728400702307242575140903059518134913125306476756853770574252584646306009560649930419921875 : Int) * 1 * 70124195836685566766360531507786968737464123953577078968602565061832778580041219913119634117156392193198706334175282149250536942796555197668445393445745864998912 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogP6) / ((1 : Rat) - (q11EdgeS003G010082P00LogY ^ 2)))) = N3.frac (48805815333169738895272020223945721612894284172643801736728400702307242575140903059518134913125306476756853770574252584646306009560649930419921875) (35062097918342783383180265753893484368732061976788539484301282530916389290020609956559817058578196096599353167087641074625268471398277598834222696722872932499456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G010082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G010082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G010082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G010082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((315126019073 : Int) * 1099511627776 - (1260504076291 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G010082P00LogUp - q11EdgeS003G010082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1260504076291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1260504076291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1260504076291 : Int) = (1 : Int) * 1099511627776 * (1260504076291 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G010082P00LogUp - q11EdgeS003G010082P00LogDown) / q11EdgeS003G010082P00LogDown) = N3.frac (1) (1260504076291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (139141444198931664037185482336501737937300372115382610008413532163747192793848688802579637801036696906639333891048193283449241104814803913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (35062097918342783383180265753893484368732061976788539484301282530916389290020609956559817058578196096599353167087641074625268471398277598834222696722872932499456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((19013065437239339922404706152914751595861548167804367785420084789356178651152628519743622943999735970349578956307451389428077480836040920 : Int) * 35062097918342783383180265753893484368732061976788539484301282530916389290020609956559817058578196096599353167087641074625268471398277598834222696722872932499456 - (48805815333169738895272020223945721612894284172643801736728400702307242575140903059518134913125306476756853770574252584646306009560649930419921875 : Int) * 139141444198931664037185482336501737937300372115382610008413532163747192793848688802579637801036696906639333891048193283449241104814803913) * (385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016 : Int) = (52701893567294301805134780185269861715134104648090116125175929518163327777110762261595351970067908973427816400212405931508055386448906873958561230632843970360815 : Int) * 139141444198931664037185482336501737937300372115382610008413532163747192793848688802579637801036696906639333891048193283449241104814803913 * 35062097918342783383180265753893484368732061976788539484301282530916389290020609956559817058578196096599353167087641074625268471398277598834222696722872932499456 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogP6) / ((1 : Rat) - (q11EdgeS003G010082P00LogY ^ 2))))) = N3.frac (52701893567294301805134780185269861715134104648090116125175929518163327777110762261595351970067908973427816400212405931508055386448906873958561230632843970360815) (385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G010082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (183908022452245052916995488783277668025995579597794501460701993866005078406442026864127153227024153262421076220495248709143616287889982980335450012183953408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((52701893567294301805134780185269861715134104648090116125175929518163327777110762261595351970067908973427816400212405931508055386448906873958561230632843970360815 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016) * (183908022452245052916995488783277668025995579597794501460701993866005078406442026864127153227024153262421076220495248709143616287889982980335450012183953408000000000000000000000 : Int) = (280080875650809724022525666214197044816311631447994686756367692118961180049303348123443414642295431964956818499570878184953570340164066041318278955666921269322322992573053833147 : Int) * 385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogP6) / ((1 : Rat) - (q11EdgeS003G010082P00LogY ^ 2))))) + ((q11EdgeS003G010082P00LogK : Rat) * L2.lo)) = N3.frac (280080875650809724022525666214197044816311631447994686756367692118961180049303348123443414642295431964956818499570878184953570340164066041318278955666921269322322992573053833147) (183908022452245052916995488783277668025995579597794501460701993866005078406442026864127153227024153262421076220495248709143616287889982980335450012183953408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (139141444198931664037185482336501737937300372115382610008413532163747192793848688802579637801036696906639333891048193283449241104814803913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (35062097918342783383180265753893484368732061976788539484301282530916389290020609956559817058578196096599353167087641074625268471398277598834222696722872932499456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((19013065437239339922404706152914751595861548167804367785420084789356178651152628519743622943999735970349578956307451389428077480836040920 : Int) * 35062097918342783383180265753893484368732061976788539484301282530916389290020609956559817058578196096599353167087641074625268471398277598834222696722872932499456 + (48805815333169738895272020223945721612894284172643801736728400702307242575140903059518134913125306476756853770574252584646306009560649930419921875 : Int) * 139141444198931664037185482336501737937300372115382610008413532163747192793848688802579637801036696906639333891048193283449241104814803913) * (385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016 : Int) = (52701893567295375533072109919525557699579031453965599799427727681801535801926213020932005069935218372395905156954894582291008020005769092690771564931313208642065 : Int) * 139141444198931664037185482336501737937300372115382610008413532163747192793848688802579637801036696906639333891048193283449241104814803913 * 35062097918342783383180265753893484368732061976788539484301282530916389290020609956559817058578196096599353167087641074625268471398277598834222696722872932499456 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogP6) / ((1 : Rat) - (q11EdgeS003G010082P00LogY ^ 2))))) = N3.frac (52701893567295375533072109919525557699579031453965599799427727681801535801926213020932005069935218372395905156954894582291008020005769092690771564931313208642065) (385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1260504076291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((52701893567295375533072109919525557699579031453965599799427727681801535801926213020932005069935218372395905156954894582291008020005769092690771564931313208642065 : Int) * 1260504076291 + (1 : Int) * 385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016) * (385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016 : Int) = (52701893567601350804676651572096986038533916897287388008970997389840324105535627835581035207985553576128885876627153298107597545669667383184825192294122977217041 : Int) * 385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016 * 1260504076291 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogP6) / ((1 : Rat) - (q11EdgeS003G010082P00LogY ^ 2))))) + ((q11EdgeS003G010082P00LogUp - q11EdgeS003G010082P00LogDown) / q11EdgeS003G010082P00LogDown)) = N3.frac (52701893567601350804676651572096986038533916897287388008970997389840324105535627835581035207985553576128885876627153298107597545669667383184825192294122977217041) (385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G010082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (183908022452245052916995488783277668025995579597794501460701993866005078406442026864127153227024153262421076220495248709143616287889982980335450012183953408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((52701893567601350804676651572096986038533916897287388008970997389840324105535627835581035207985553576128885876627153298107597545669667383184825192294122977217041 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016) * (183908022452245052916995488783277668025995579597794501460701993866005078406442026864127153227024153262421076220495248709143616287889982980335450012183953408000000000000000000000 : Int) = (280080875650956136395264140841229642147277521424392643861960025547900209836881689507218097546681045416793111458642737392452467858749599475646367653115671342769826511310800646213 : Int) * 385683077101770617214982923292828328056052681744673934327314107840080282190226709522157987644360157062592884837964051820877953185381053587176449663951602257494016 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogP6) / ((1 : Rat) - (q11EdgeS003G010082P00LogY ^ 2))))) + ((q11EdgeS003G010082P00LogUp - q11EdgeS003G010082P00LogDown) / q11EdgeS003G010082P00LogDown)) + ((q11EdgeS003G010082P00LogK : Rat) * L2.hi)) = N3.frac (280080875650956136395264140841229642147277521424392643861960025547900209836881689507218097546681045416793111458642737392452467858749599475646367653115671342769826511310800646213) (183908022452245052916995488783277668025995579597794501460701993866005078406442026864127153227024153262421076220495248709143616287889982980335450012183953408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (183908022452245052916995488783277668025995579597794501460701993866005078406442026864127153227024153262421076220495248709143616287889982980335450012183953408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1674490190202 : Int) * 183908022452245052916995488783277668025995579597794501460701993866005078406442026864127153227024153262421076220495248709143616287889982980335450012183953408000000000000000000000 ≤ (280080875650809724022525666214197044816311631447994686756367692118961180049303348123443414642295431964956818499570878184953570340164066041318278955666921269322322992573053833147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15737911563194818824060336963272848744684515852422157767932667462307604215393401745490694039266958542737929012919501253703494000174850783010584936797337561629978678734274691072 rfl
  have hInt114 : (280080875650809724022525666214197044816311631447994686756367692118961180049303348123443414642295431964956818499570878184953570340164066041318278955666921269322322992573053833147 : Int) * 1099511627776 < ((1674490190202 : Int)+1) * 183908022452245052916995488783277668025995579597794501460701993866005078406442026864127153227024153262421076220495248709143616287889982980335450012183953408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168170110889050234092935151820004819281311063745372343692769326403697474191048625118636459187757194719683147207575747455440122287715132197324865075386615846370021321265725308927 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogP6) / ((1 : Rat) - (q11EdgeS003G010082P00LogY ^ 2))))) + ((q11EdgeS003G010082P00LogK : Rat) * L2.lo))) = N3.frac (1674490190202) 1099511627776 := root129_rdn_cert (1674490190202 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (183908022452245052916995488783277668025995579597794501460701993866005078406442026864127153227024153262421076220495248709143616287889982980335450012183953408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1674490190203 : Int)-1) * 183908022452245052916995488783277668025995579597794501460701993866005078406442026864127153227024153262421076220495248709143616287889982980335450012183953408000000000000000000000 < (280080875650956136395264140841229642147277521424392643861960025547900209836881689507218097546681045416793111458642737392452467858749599475646367653115671342769826511310800646213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176720017839421502735945920946731547026524554183274198886824933860721244211719317164755909664111606245445592404725657639090573463523251353793356529661487532457693967488320012287 rfl
  have hInt118 : (280080875650956136395264140841229642147277521424392643861960025547900209836881689507218097546681045416793111458642737392452467858749599475646367653115671342769826511310800646213 : Int) * 1099511627776 ≤ (1674490190203 : Int) * 183908022452245052916995488783277668025995579597794501460701993866005078406442026864127153227024153262421076220495248709143616287889982980335450012183953408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7188004612823550181049567836546120999471025414520302573877060005283834194722709699371243562912547016975483815769591070053042824366731626542093482522465875542306032511679987712 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogP6) / ((1 : Rat) - (q11EdgeS003G010082P00LogY ^ 2))))) + ((q11EdgeS003G010082P00LogUp - q11EdgeS003G010082P00LogDown) / q11EdgeS003G010082P00LogDown)) + ((q11EdgeS003G010082P00LogK : Rat) * L2.hi))) = N3.frac (1674490190203) 1099511627776 := root129_rup_cert (1674490190203 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G010082P00LogPositive.lo = N3.frac (837245095101) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G010082P00LogPositive.hi = N3.frac (1674490190203) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1674490190202 : Int) * 549755813888 = (837245095101 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogP6) / ((1 : Rat) - (q11EdgeS003G010082P00LogY ^ 2))))) + ((q11EdgeS003G010082P00LogK : Rat) * L2.lo))) = q11EdgeS003G010082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1674490190203 : Int) * 1099511627776 = (1674490190203 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082P00LogY * q11EdgeS003G010082P00LogP6) / ((1 : Rat) - (q11EdgeS003G010082P00LogY ^ 2))))) + ((q11EdgeS003G010082P00LogUp - q11EdgeS003G010082P00LogDown) / q11EdgeS003G010082P00LogDown)) + ((q11EdgeS003G010082P00LogK : Rat) * L2.hi))) = q11EdgeS003G010082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G010082P00LogValue : QI := ⟨((837245095101 : Rat) / 549755813888), ((1674490190203 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G010082P00LogValue_exact : logI q11EdgeS003G010082P00LogArgument = q11EdgeS003G010082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G010082P00LogArgument q11EdgeS003G010082P00LogK q11EdgeS003G010082P00LogPositive q11EdgeS003G010082P00LogValue q11EdgeS003G010082P00LogK_exact q11EdgeS003G010082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P00LogArgument = N3.frac (457987443328722731809247826055993289173681) (99873242932482800886878219161242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99873242932482800886878219161242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99873242932482800886878219161242024999999 rfl
  have hInt7 : (0 : Int) * 99873242932482800886878219161242025000000 < (457987443328722731809247826055993289173681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457987443328722731809247826055993289173680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G010082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P00LogPositive.lo = N3.frac (837245095101) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G010082P00LogPositive.hi = N3.frac (1674490190203) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G010082P00LogValue.lo = N3.frac (837245095101) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G010082P00LogValue.hi = N3.frac (1674490190203) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (837245095101 : Int) * 549755813888 = (837245095101 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G010082P00LogPositive.lo = q11EdgeS003G010082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1674490190203 : Int) * 1099511627776 = (1674490190203 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G010082P00LogPositive.hi = q11EdgeS003G010082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G010082P00AtanMagnitude : Rat := ((672463381766283253959 : Rat) / 76029228012500000000)
def q11EdgeS003G010082P00AtanReduced : Rat := ((76029228012500000000 : Rat) / 672463381766283253959)
def q11EdgeS003G010082P00AtanRatio : Rat := ((76029228012500000000 : Rat) / 672463381766283253959)
def q11EdgeS003G010082P00AtanDown : Rat := ((124311631707 : Rat) / 1099511627776)
def q11EdgeS003G010082P00AtanUp : Rat := ((31077907927 : Rat) / 274877906944)
def q11EdgeS003G010082P00AtanIndex : Nat := 0
theorem q11EdgeS003G010082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G010082P00AtanArgument = q11EdgeS003G010082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G010082P00AtanArgument = N3.frac (672463381766283253959) (76029228012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (0 : Int) * 76029228012500000000 ≤ (672463381766283253959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 672463381766283253959 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G010082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G010082P00AtanMagnitude = N3.frac (672463381766283253959) (76029228012500000000) := rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (672463381766283253959 : Int) * 76029228012500000000 = (672463381766283253959 : Int) * 76029228012500000000 := rfl
  have hBridge11 : q11EdgeS003G010082P00AtanArgument = q11EdgeS003G010082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G010082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G010082P00AtanMagnitude = q11EdgeS003G010082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G010082P00AtanMagnitude = N3.frac (672463381766283253959) (76029228012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (1 : Int) * 76029228012500000000 < (672463381766283253959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596434153753783253958 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G010082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (672463381766283253959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (672463381766283253959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 76029228012500000000 * (672463381766283253959 : Int) = (76029228012500000000 : Int) * 1 * (672463381766283253959 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G010082P00AtanMagnitude) = N3.frac (76029228012500000000) (672463381766283253959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G010082P00AtanReduced = N3.frac (76029228012500000000) (672463381766283253959) := rfl
  have hInt14 : (672463381766283253959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (672463381766283253959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (76029228012500000000 : Int) * 672463381766283253959 = (76029228012500000000 : Int) * 672463381766283253959 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G010082P00AtanMagnitude) = q11EdgeS003G010082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G010082P00AtanIndex_exact : atIdx q11EdgeS003G010082P00AtanReduced = q11EdgeS003G010082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G010082P00AtanReduced = N3.frac (76029228012500000000) (672463381766283253959) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (672463381766283253959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 672463381766283253958 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (76029228012500000000 : Int) * 8 < (1 : Int) * 672463381766283253959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64229557666283253958 rfl
  have hBridge13 : q11EdgeS003G010082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G010082P00AtanIndex]
theorem q11EdgeS003G010082P00AtanRatio_exact : (q11EdgeS003G010082P00AtanReduced - (q11EdgeS003G010082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G010082P00AtanReduced * ((q11EdgeS003G010082P00AtanIndex : Rat) / 4)) = q11EdgeS003G010082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G010082P00AtanReduced = N3.frac (76029228012500000000) (672463381766283253959) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G010082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G010082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G010082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G010082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (672463381766283253959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (672463381766283253959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((76029228012500000000 : Int) * 1 - (0 : Int) * 672463381766283253959) * (672463381766283253959 : Int) = (76029228012500000000 : Int) * 672463381766283253959 * 1 := rfl
  have hBridge16 : (q11EdgeS003G010082P00AtanReduced - ((q11EdgeS003G010082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (76029228012500000000) (672463381766283253959) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (672463381766283253959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76029228012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 672463381766283253959 * 1 := rfl
  have hBridge22 : (q11EdgeS003G010082P00AtanReduced * ((q11EdgeS003G010082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G010082P00AtanReduced * ((q11EdgeS003G010082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (672463381766283253959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (672463381766283253959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (76029228012500000000 : Int) * 1 * (672463381766283253959 : Int) = (76029228012500000000 : Int) * 672463381766283253959 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082P00AtanReduced - ((q11EdgeS003G010082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P00AtanReduced * ((q11EdgeS003G010082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (76029228012500000000) (672463381766283253959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G010082P00AtanRatio = N3.frac (76029228012500000000) (672463381766283253959) := rfl
  have hInt35 : (672463381766283253959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (672463381766283253959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (76029228012500000000 : Int) * 672463381766283253959 = (76029228012500000000 : Int) * 672463381766283253959 := rfl
  have hBridge38 : ((q11EdgeS003G010082P00AtanReduced - ((q11EdgeS003G010082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P00AtanReduced * ((q11EdgeS003G010082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G010082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G010082P00AtanDown_exact : rdn q11EdgeS003G010082P00AtanRatio = q11EdgeS003G010082P00AtanDown := by
  have hBridge1 : q11EdgeS003G010082P00AtanRatio = N3.frac (76029228012500000000) (672463381766283253959) := rfl
  have hInt2 : 0 < (672463381766283253959 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124311631707 : Int) * 672463381766283253959 ≤ (76029228012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2589258807242321987 rfl
  have hInt4 : (76029228012500000000 : Int) * 1099511627776 < ((124311631707 : Int)+1) * 672463381766283253959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 669874122959040931971 rfl
  have hBridge5 : (rdn q11EdgeS003G010082P00AtanRatio) = N3.frac (124311631707) 1099511627776 := root129_rdn_cert (124311631707 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P00AtanDown = N3.frac (124311631707) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124311631707 : Int) * 1099511627776 = (124311631707 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G010082P00AtanRatio) = q11EdgeS003G010082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G010082P00AtanUp_exact : rup q11EdgeS003G010082P00AtanRatio = q11EdgeS003G010082P00AtanUp := by
  have hBridge1 : q11EdgeS003G010082P00AtanRatio = N3.frac (76029228012500000000) (672463381766283253959) := rfl
  have hInt2 : 0 < (672463381766283253959 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124311631708 : Int)-1) * 672463381766283253959 < (76029228012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2589258807242321986 rfl
  have hInt4 : (76029228012500000000 : Int) * 1099511627776 ≤ (124311631708 : Int) * 672463381766283253959 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 669874122959040931972 rfl
  have hBridge5 : (rup q11EdgeS003G010082P00AtanRatio) = N3.frac (124311631708) 1099511627776 := root129_rup_cert (124311631708 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P00AtanUp = N3.frac (31077907927) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124311631708 : Int) * 274877906944 = (31077907927 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G010082P00AtanRatio) = q11EdgeS003G010082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G010082P00AtanH0 : Rat := ((989962343067716717343054000505781996241141805278208517578214446027485094972616939213066590492688886607429846472600185347637 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G010082P00AtanH1 : Rat := ((816104860973774480968438713663435800908696660995038018072509489643013382904517042918295618057425481 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G010082P00AtanH2 : Rat := ((134817261915072526173271015633191384791332695152801184892854379336058132357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G010082P00AtanH3 : Rat := ((15918354837274537772607041732621604041247910405271 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G010082P00AtanH4 : Rat := ((13159103579762009652163295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G010082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P00AtanP1 : Rat := ((15453381777656807733849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G010082P00AtanP2 : Rat := ((238807008366015479059941001738589858820354801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G010082P00AtanP3 : Rat := ((3690375871460120440196959178109265804159035772712511458238957359049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G010082P00AtanP4 : Rat := ((57028787244726187005949657474908994577835202661265523353725829446463238633398515523749601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G010082P00AtanP5 : Rat := ((881287621609518646146801990866034876348783069220877510256958120186618657467352397208251481470895599772127944249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G010082P00AtanP6 : Rat := ((13618874072655043381725224096419895337813974542102881239977870661495150517158060488840333607507840587056683278304765586327672702184401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G010082P00AtanH6_exact : hsum (-q11EdgeS003G010082P00AtanDown ^ 2) 6 0 = q11EdgeS003G010082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G010082P00AtanDown = N3.frac (124311631707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124311631707 : Int) * (124311631707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15453381777656807733849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P00AtanDown ^ 2) = (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) := pow_two q11EdgeS003G010082P00AtanDown
  have hBridge8 : (q11EdgeS003G010082P00AtanDown ^ 2) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P00AtanDown ^ 2)) = N3.frac (-15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G010082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G010082P00AtanH5_exact : hsum (-q11EdgeS003G010082P00AtanDown ^ 2) 5 1 = q11EdgeS003G010082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G010082P00AtanDown = N3.frac (124311631707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124311631707 : Int) * (124311631707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15453381777656807733849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P00AtanDown ^ 2) = (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) := pow_two q11EdgeS003G010082P00AtanDown
  have hBridge8 : (q11EdgeS003G010082P00AtanDown ^ 2) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P00AtanDown ^ 2)) = N3.frac (-15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15453381777656807733849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH6)) = q11EdgeS003G010082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P00AtanDown ^ 2) 5 0 q11EdgeS003G010082P00AtanH6 q11EdgeS003G010082P00AtanH5 q11EdgeS003G010082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b6760ac0250698e4 : q11EdgeS003G010082P00AtanH4 = N3.frac (13159103579762009652163295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P00AtanH4_exact : hsum (-q11EdgeS003G010082P00AtanDown ^ 2) 4 2 = q11EdgeS003G010082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G010082P00AtanDown = N3.frac (124311631707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124311631707 : Int) * (124311631707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15453381777656807733849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P00AtanDown ^ 2) = (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) := pow_two q11EdgeS003G010082P00AtanDown
  have hBridge8 : (q11EdgeS003G010082P00AtanDown ^ 2) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P00AtanDown ^ 2)) = N3.frac (-15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P00AtanH4 = N3.frac (13159103579762009652163295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6760ac0250698e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15453381777656807733849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15453381777656807733849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH5) = N3.frac (-15453381777656807733849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15453381777656807733849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13159103579762009652163295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH5)) = N3.frac (13159103579762009652163295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13159103579762009652163295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13159103579762009652163295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH5)) = q11EdgeS003G010082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P00AtanDown ^ 2) 4 1 q11EdgeS003G010082P00AtanH5 q11EdgeS003G010082P00AtanH4 q11EdgeS003G010082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fe87dabdecb2c0c8 : q11EdgeS003G010082P00AtanH3 = N3.frac (15918354837274537772607041732621604041247910405271) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P00AtanH3_exact : hsum (-q11EdgeS003G010082P00AtanDown ^ 2) 3 3 = q11EdgeS003G010082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G010082P00AtanDown = N3.frac (124311631707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124311631707 : Int) * (124311631707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15453381777656807733849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P00AtanDown ^ 2) = (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) := pow_two q11EdgeS003G010082P00AtanDown
  have hBridge8 : (q11EdgeS003G010082P00AtanDown ^ 2) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P00AtanDown ^ 2)) = N3.frac (-15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P00AtanH3 = N3.frac (15918354837274537772607041732621604041247910405271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fe87dabdecb2c0c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P00AtanH4 = N3.frac (13159103579762009652163295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6760ac0250698e4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15453381777656807733849 : Int) * (13159103579762009652163295 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-22594739052199189661927346751072739281049652495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH4) = N3.frac (-22594739052199189661927346751072739281049652495) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-22594739052199189661927346751072739281049652495 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15918354837274537772607041732621604041247910405271 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH4)) = N3.frac (15918354837274537772607041732621604041247910405271) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15918354837274537772607041732621604041247910405271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15918354837274537772607041732621604041247910405271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH4)) = q11EdgeS003G010082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P00AtanDown ^ 2) 3 2 q11EdgeS003G010082P00AtanH4 q11EdgeS003G010082P00AtanH3 q11EdgeS003G010082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_189a37837858f8c2 : q11EdgeS003G010082P00AtanH2 = N3.frac (134817261915072526173271015633191384791332695152801184892854379336058132357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P00AtanH2_exact : hsum (-q11EdgeS003G010082P00AtanDown ^ 2) 2 4 = q11EdgeS003G010082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G010082P00AtanDown = N3.frac (124311631707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124311631707 : Int) * (124311631707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15453381777656807733849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P00AtanDown ^ 2) = (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) := pow_two q11EdgeS003G010082P00AtanDown
  have hBridge8 : (q11EdgeS003G010082P00AtanDown ^ 2) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P00AtanDown ^ 2)) = N3.frac (-15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P00AtanH2 = N3.frac (134817261915072526173271015633191384791332695152801184892854379336058132357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_189a37837858f8c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P00AtanH3 = N3.frac (15918354837274537772607041732621604041247910405271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fe87dabdecb2c0c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-15453381777656807733849 : Int) * (15918354837274537772607041732621604041247910405271 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-245992414572613440928578384802668185476712981324294976501859632694718079 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH3) = N3.frac (-245992414572613440928578384802668185476712981324294976501859632694718079) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-245992414572613440928578384802668185476712981324294976501859632694718079 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134817261915072526173271015633191384791332695152801184892854379336058132357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH3)) = N3.frac (134817261915072526173271015633191384791332695152801184892854379336058132357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134817261915072526173271015633191384791332695152801184892854379336058132357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134817261915072526173271015633191384791332695152801184892854379336058132357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH3)) = q11EdgeS003G010082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P00AtanDown ^ 2) 2 3 q11EdgeS003G010082P00AtanH3 q11EdgeS003G010082P00AtanH2 q11EdgeS003G010082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4bf575f225b1667a : q11EdgeS003G010082P00AtanH1 = N3.frac (816104860973774480968438713663435800908696660995038018072509489643013382904517042918295618057425481) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P00AtanH1_exact : hsum (-q11EdgeS003G010082P00AtanDown ^ 2) 1 5 = q11EdgeS003G010082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G010082P00AtanDown = N3.frac (124311631707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124311631707 : Int) * (124311631707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15453381777656807733849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P00AtanDown ^ 2) = (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) := pow_two q11EdgeS003G010082P00AtanDown
  have hBridge8 : (q11EdgeS003G010082P00AtanDown ^ 2) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P00AtanDown ^ 2)) = N3.frac (-15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P00AtanH1 = N3.frac (816104860973774480968438713663435800908696660995038018072509489643013382904517042918295618057425481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4bf575f225b1667a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P00AtanH2 = N3.frac (134817261915072526173271015633191384791332695152801184892854379336058132357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_189a37837858f8c2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15453381777656807733849 : Int) * (134817261915072526173271015633191384791332695152801184892854379336058132357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2083382618591966917881547737280587737781526704091099452367176456180403840343189613514928471052093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH2) = N3.frac (-2083382618591966917881547737280587737781526704091099452367176456180403840343189613514928471052093) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2083382618591966917881547737280587737781526704091099452367176456180403840343189613514928471052093 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816104860973774480968438713663435800908696660995038018072509489643013382904517042918295618057425481 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH2)) = N3.frac (816104860973774480968438713663435800908696660995038018072509489643013382904517042918295618057425481) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816104860973774480968438713663435800908696660995038018072509489643013382904517042918295618057425481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816104860973774480968438713663435800908696660995038018072509489643013382904517042918295618057425481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH2)) = q11EdgeS003G010082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P00AtanDown ^ 2) 1 4 q11EdgeS003G010082P00AtanH2 q11EdgeS003G010082P00AtanH1 q11EdgeS003G010082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a103ad1fc721cf85 : q11EdgeS003G010082P00AtanH0 = N3.frac (989962343067716717343054000505781996241141805278208517578214446027485094972616939213066590492688886607429846472600185347637) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P00AtanH0_exact : hsum (-q11EdgeS003G010082P00AtanDown ^ 2) 0 6 = q11EdgeS003G010082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G010082P00AtanDown = N3.frac (124311631707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124311631707 : Int) * (124311631707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15453381777656807733849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P00AtanDown ^ 2) = (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) := pow_two q11EdgeS003G010082P00AtanDown
  have hBridge8 : (q11EdgeS003G010082P00AtanDown ^ 2) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P00AtanDown ^ 2)) = N3.frac (-15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P00AtanH0 = N3.frac (989962343067716717343054000505781996241141805278208517578214446027485094972616939213066590492688886607429846472600185347637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a103ad1fc721cf85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P00AtanH1 = N3.frac (816104860973774480968438713663435800908696660995038018072509489643013382904517042918295618057425481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4bf575f225b1667a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15453381777656807733849 : Int) * (816104860973774480968438713663435800908696660995038018072509489643013382904517042918295618057425481 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4203859995743089674474880715377575375794924961042534861589406240664239503866920719346870520164178495392874736907599602123 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH1) = N3.frac (-4203859995743089674474880715377575375794924961042534861589406240664239503866920719346870520164178495392874736907599602123) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4203859995743089674474880715377575375794924961042534861589406240664239503866920719346870520164178495392874736907599602123 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989962343067716717343054000505781996241141805278208517578214446027485094972616939213066590492688886607429846472600185347637 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH1)) = N3.frac (989962343067716717343054000505781996241141805278208517578214446027485094972616939213066590492688886607429846472600185347637) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989962343067716717343054000505781996241141805278208517578214446027485094972616939213066590492688886607429846472600185347637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989962343067716717343054000505781996241141805278208517578214446027485094972616939213066590492688886607429846472600185347637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P00AtanDown ^ 2)) * q11EdgeS003G010082P00AtanH1)) = q11EdgeS003G010082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P00AtanDown ^ 2) 0 5 q11EdgeS003G010082P00AtanH1 q11EdgeS003G010082P00AtanH0 q11EdgeS003G010082P00AtanH1_exact hBridge33
theorem q11EdgeS003G010082P00AtanP0_exact : (q11EdgeS003G010082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G010082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d85cb081a654409a : q11EdgeS003G010082P00AtanP1 = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P00AtanP1_exact : (q11EdgeS003G010082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G010082P00AtanP1 = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d85cb081a654409a
  have hBridge2 : q11EdgeS003G010082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P00AtanDown = N3.frac (124311631707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124311631707 : Int) * (124311631707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15453381777656807733849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P00AtanDown ^ 2) = (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) := pow_two q11EdgeS003G010082P00AtanDown
  have hBridge10 : (q11EdgeS003G010082P00AtanDown ^ 2) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15453381777656807733849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15453381777656807733849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P00AtanP0 * (q11EdgeS003G010082P00AtanDown ^ 2)) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15453381777656807733849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15453381777656807733849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P00AtanP0 * (q11EdgeS003G010082P00AtanDown ^ 2)) = q11EdgeS003G010082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P00AtanDown ^ 2) 0 q11EdgeS003G010082P00AtanP0 q11EdgeS003G010082P00AtanP1 q11EdgeS003G010082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_68e91e46e08567c0 : q11EdgeS003G010082P00AtanP2 = N3.frac (238807008366015479059941001738589858820354801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P00AtanP2_exact : (q11EdgeS003G010082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G010082P00AtanP2 = N3.frac (238807008366015479059941001738589858820354801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68e91e46e08567c0
  have hBridge2 : q11EdgeS003G010082P00AtanP1 = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d85cb081a654409a
  have hBridge3 : q11EdgeS003G010082P00AtanDown = N3.frac (124311631707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124311631707 : Int) * (124311631707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15453381777656807733849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P00AtanDown ^ 2) = (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) := pow_two q11EdgeS003G010082P00AtanDown
  have hBridge10 : (q11EdgeS003G010082P00AtanDown ^ 2) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15453381777656807733849 : Int) * (15453381777656807733849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (238807008366015479059941001738589858820354801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P00AtanP1 * (q11EdgeS003G010082P00AtanDown ^ 2)) = N3.frac (238807008366015479059941001738589858820354801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238807008366015479059941001738589858820354801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (238807008366015479059941001738589858820354801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P00AtanP1 * (q11EdgeS003G010082P00AtanDown ^ 2)) = q11EdgeS003G010082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P00AtanDown ^ 2) 1 q11EdgeS003G010082P00AtanP1 q11EdgeS003G010082P00AtanP2 q11EdgeS003G010082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d98cb4a8635fb4f4 : q11EdgeS003G010082P00AtanP3 = N3.frac (3690375871460120440196959178109265804159035772712511458238957359049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P00AtanP3_exact : (q11EdgeS003G010082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G010082P00AtanP3 = N3.frac (3690375871460120440196959178109265804159035772712511458238957359049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d98cb4a8635fb4f4
  have hBridge2 : q11EdgeS003G010082P00AtanP2 = N3.frac (238807008366015479059941001738589858820354801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68e91e46e08567c0
  have hBridge3 : q11EdgeS003G010082P00AtanDown = N3.frac (124311631707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124311631707 : Int) * (124311631707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15453381777656807733849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P00AtanDown ^ 2) = (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) := pow_two q11EdgeS003G010082P00AtanDown
  have hBridge10 : (q11EdgeS003G010082P00AtanDown ^ 2) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238807008366015479059941001738589858820354801 : Int) * (15453381777656807733849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3690375871460120440196959178109265804159035772712511458238957359049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P00AtanP2 * (q11EdgeS003G010082P00AtanDown ^ 2)) = N3.frac (3690375871460120440196959178109265804159035772712511458238957359049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3690375871460120440196959178109265804159035772712511458238957359049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3690375871460120440196959178109265804159035772712511458238957359049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P00AtanP2 * (q11EdgeS003G010082P00AtanDown ^ 2)) = q11EdgeS003G010082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P00AtanDown ^ 2) 2 q11EdgeS003G010082P00AtanP2 q11EdgeS003G010082P00AtanP3 q11EdgeS003G010082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_09cfae4c7e32b93c : q11EdgeS003G010082P00AtanP4 = N3.frac (57028787244726187005949657474908994577835202661265523353725829446463238633398515523749601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P00AtanP4_exact : (q11EdgeS003G010082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G010082P00AtanP4 = N3.frac (57028787244726187005949657474908994577835202661265523353725829446463238633398515523749601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09cfae4c7e32b93c
  have hBridge2 : q11EdgeS003G010082P00AtanP3 = N3.frac (3690375871460120440196959178109265804159035772712511458238957359049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d98cb4a8635fb4f4
  have hBridge3 : q11EdgeS003G010082P00AtanDown = N3.frac (124311631707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124311631707 : Int) * (124311631707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15453381777656807733849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P00AtanDown ^ 2) = (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) := pow_two q11EdgeS003G010082P00AtanDown
  have hBridge10 : (q11EdgeS003G010082P00AtanDown ^ 2) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3690375871460120440196959178109265804159035772712511458238957359049 : Int) * (15453381777656807733849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (57028787244726187005949657474908994577835202661265523353725829446463238633398515523749601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P00AtanP3 * (q11EdgeS003G010082P00AtanDown ^ 2)) = N3.frac (57028787244726187005949657474908994577835202661265523353725829446463238633398515523749601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57028787244726187005949657474908994577835202661265523353725829446463238633398515523749601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (57028787244726187005949657474908994577835202661265523353725829446463238633398515523749601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P00AtanP3 * (q11EdgeS003G010082P00AtanDown ^ 2)) = q11EdgeS003G010082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P00AtanDown ^ 2) 3 q11EdgeS003G010082P00AtanP3 q11EdgeS003G010082P00AtanP4 q11EdgeS003G010082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fed8301cb5b0409f : q11EdgeS003G010082P00AtanP5 = N3.frac (881287621609518646146801990866034876348783069220877510256958120186618657467352397208251481470895599772127944249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P00AtanP5_exact : (q11EdgeS003G010082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G010082P00AtanP5 = N3.frac (881287621609518646146801990866034876348783069220877510256958120186618657467352397208251481470895599772127944249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fed8301cb5b0409f
  have hBridge2 : q11EdgeS003G010082P00AtanP4 = N3.frac (57028787244726187005949657474908994577835202661265523353725829446463238633398515523749601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09cfae4c7e32b93c
  have hBridge3 : q11EdgeS003G010082P00AtanDown = N3.frac (124311631707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124311631707 : Int) * (124311631707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15453381777656807733849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P00AtanDown ^ 2) = (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) := pow_two q11EdgeS003G010082P00AtanDown
  have hBridge10 : (q11EdgeS003G010082P00AtanDown ^ 2) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57028787244726187005949657474908994577835202661265523353725829446463238633398515523749601 : Int) * (15453381777656807733849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (881287621609518646146801990866034876348783069220877510256958120186618657467352397208251481470895599772127944249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P00AtanP4 * (q11EdgeS003G010082P00AtanDown ^ 2)) = N3.frac (881287621609518646146801990866034876348783069220877510256958120186618657467352397208251481470895599772127944249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (881287621609518646146801990866034876348783069220877510256958120186618657467352397208251481470895599772127944249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (881287621609518646146801990866034876348783069220877510256958120186618657467352397208251481470895599772127944249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P00AtanP4 * (q11EdgeS003G010082P00AtanDown ^ 2)) = q11EdgeS003G010082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P00AtanDown ^ 2) 4 q11EdgeS003G010082P00AtanP4 q11EdgeS003G010082P00AtanP5 q11EdgeS003G010082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a87595e0d18c1ed6 : q11EdgeS003G010082P00AtanP6 = N3.frac (13618874072655043381725224096419895337813974542102881239977870661495150517158060488840333607507840587056683278304765586327672702184401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P00AtanP6_exact : (q11EdgeS003G010082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G010082P00AtanP6 = N3.frac (13618874072655043381725224096419895337813974542102881239977870661495150517158060488840333607507840587056683278304765586327672702184401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a87595e0d18c1ed6
  have hBridge2 : q11EdgeS003G010082P00AtanP5 = N3.frac (881287621609518646146801990866034876348783069220877510256958120186618657467352397208251481470895599772127944249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fed8301cb5b0409f
  have hBridge3 : q11EdgeS003G010082P00AtanDown = N3.frac (124311631707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124311631707 : Int) * (124311631707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15453381777656807733849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P00AtanDown ^ 2) = (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanDown) := pow_two q11EdgeS003G010082P00AtanDown
  have hBridge10 : (q11EdgeS003G010082P00AtanDown ^ 2) = N3.frac (15453381777656807733849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (881287621609518646146801990866034876348783069220877510256958120186618657467352397208251481470895599772127944249 : Int) * (15453381777656807733849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13618874072655043381725224096419895337813974542102881239977870661495150517158060488840333607507840587056683278304765586327672702184401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P00AtanP5 * (q11EdgeS003G010082P00AtanDown ^ 2)) = N3.frac (13618874072655043381725224096419895337813974542102881239977870661495150517158060488840333607507840587056683278304765586327672702184401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13618874072655043381725224096419895337813974542102881239977870661495150517158060488840333607507840587056683278304765586327672702184401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13618874072655043381725224096419895337813974542102881239977870661495150517158060488840333607507840587056683278304765586327672702184401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P00AtanP5 * (q11EdgeS003G010082P00AtanDown ^ 2)) = q11EdgeS003G010082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P00AtanDown ^ 2) 5 q11EdgeS003G010082P00AtanP5 q11EdgeS003G010082P00AtanP6 q11EdgeS003G010082P00AtanP5_exact hBridge19
def q11EdgeS003G010082P00AtanSeries : QI := ⟨((1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197 : Rat) / (5005 * 2 ^ 520)), ((1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G010082P00AtanShifted : QI := ⟨((1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197 : Rat) / (5005 * 2 ^ 520)), ((1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G010082P00AtanPositive : QI := ⟨((477807612669217325812214229901791982995318631393434369060858897788988774499511418131678770549693793498460675073805240792599098807278115203591321480431078558465714840211968673 : Rat) / (95462799072265625 * 2 ^ 520)), ((477807612669540200827718588739360142123038098534802343638638933392576098826898267460883039162151213224029881739486977507213809560606208392800651905721548429356805853719670111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G010082P00AtanValue : QI := ⟨((400830712433 : Rat) / 274877906944), ((801661424867 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_55d59ac9cb6e3d39 : q11EdgeS003G010082P00AtanSeries.lo = N3.frac (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9b7f2315bb6fef2 : q11EdgeS003G010082P00AtanSeries.hi = N3.frac (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P00AtanSeries_exact : atser q11EdgeS003G010082P00AtanRatio = q11EdgeS003G010082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G010082P00AtanRatio q11EdgeS003G010082P00AtanDown q11EdgeS003G010082P00AtanUp q11EdgeS003G010082P00AtanH0 q11EdgeS003G010082P00AtanP6 q11EdgeS003G010082P00AtanSeries
    q11EdgeS003G010082P00AtanDown_exact q11EdgeS003G010082P00AtanUp_exact q11EdgeS003G010082P00AtanH0_exact q11EdgeS003G010082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P00AtanDown = N3.frac (124311631707) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082P00AtanUp = N3.frac (31077907927) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G010082P00AtanH0 = N3.frac (989962343067716717343054000505781996241141805278208517578214446027485094972616939213066590492688886607429846472600185347637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a103ad1fc721cf85
  have hBridge7 : q11EdgeS003G010082P00AtanP6 = N3.frac (13618874072655043381725224096419895337813974542102881239977870661495150517158060488840333607507840587056683278304765586327672702184401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a87595e0d18c1ed6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (124311631707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124311631707 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G010082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (124311631707 : Int) * (989962343067716717343054000505781996241141805278208517578214446027485094972616939213066590492688886607429846472600185347637 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (123063834195232785127756748485487763240760078458905765909933429781235756325667874197444340399393328548074703764541427307595388506726359 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanH0) = N3.frac (123063834195232785127756748485487763240760078458905765909933429781235756325667874197444340399393328548074703764541427307595388506726359) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (124311631707 : Int) * (13618874072655043381725224096419895337813974542102881239977870661495150517158060488840333607507840587056683278304765586327672702184401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1692984457983904912525133872146191886461817153755767338007688542501865617055483399795147934943529369173057082825567402870533563576384751512402507 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanP6) = N3.frac (1692984457983904912525133872146191886461817153755767338007688542501865617055483399795147934943529369173057082825567402870533563576384751512402507) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692984457983904912525133872146191886461817153755767338007688542501865617055483399795147934943529369173057082825567402870533563576384751512402507 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1692984457983904912525133872146191886461817153755767338007688542501865617055483399795147934943529369173057082825567402870533563576384751512402507 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanP6) / (13 : Rat)) = N3.frac (1692984457983904912525133872146191886461817153755767338007688542501865617055483399795147934943529369173057082825567402870533563576384751512402507) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((123063834195232785127756748485487763240760078458905765909933429781235756325667874197444340399393328548074703764541427307595388506726359 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1692984457983904912525133872146191886461817153755767338007688542501865617055483399795147934943529369173057082825567402870533563576384751512402507 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanH0) - ((q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanP6) / (13 : Rat))) = N3.frac (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((123063834195232785127756748485487763240760078458905765909933429781235756325667874197444340399393328548074703764541427307595388506726359 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1692984457983904912525133872146191886461817153755767338007688542501865617055483399795147934943529369173057082825567402870533563576384751512402507 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1934075606052729904565957211020850312659075899152396220304379773405133264566399353378071136803686440129287336372074642547496072560834371688564536283537245776587 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanH0) + ((q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanP6) / (13 : Rat))) = N3.frac (1934075606052729904565957211020850312659075899152396220304379773405133264566399353378071136803686440129287336372074642547496072560834371688564536283537245776587) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31077907927 : Int) * 1099511627776 - (124311631707 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G010082P00AtanUp - q11EdgeS003G010082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1934075606052729904565957211020850312659075899152396220304379773405133264566399353378071136803686440129287336372074642547496072560834371688564536283537245776587 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanH0) + ((q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P00AtanUp - q11EdgeS003G010082P00AtanDown)) = N3.frac (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G010082P00AtanSeries.lo = N3.frac (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55d59ac9cb6e3d39
  have hBridge52 : q11EdgeS003G010082P00AtanSeries.hi = N3.frac (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9b7f2315bb6fef2
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanH0) - ((q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanP6) / (13 : Rat))) = q11EdgeS003G010082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanH0) + ((q11EdgeS003G010082P00AtanDown * q11EdgeS003G010082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P00AtanUp - q11EdgeS003G010082P00AtanDown)) = q11EdgeS003G010082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_683011411baf825e : q11EdgeS003G010082P00AtanShifted.lo = N3.frac (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e002e3df958538e : q11EdgeS003G010082P00AtanShifted.hi = N3.frac (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P00AtanShifted_exact : atanS q11EdgeS003G010082P00AtanReduced = q11EdgeS003G010082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G010082P00AtanReduced q11EdgeS003G010082P00AtanRatio q11EdgeS003G010082P00AtanIndex q11EdgeS003G010082P00AtanSeries q11EdgeS003G010082P00AtanShifted
    q11EdgeS003G010082P00AtanIndex_exact q11EdgeS003G010082P00AtanRatio_exact q11EdgeS003G010082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P00AtanSeries.lo = N3.frac (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55d59ac9cb6e3d39
  have hBridge5 : q11EdgeS003G010082P00AtanSeries.hi = N3.frac (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9b7f2315bb6fef2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G010082P00AtanSeries.lo) = N3.frac (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G010082P00AtanSeries.hi) = N3.frac (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G010082P00AtanShifted.lo = N3.frac (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_683011411baf825e
  have hBridge17 : q11EdgeS003G010082P00AtanShifted.hi = N3.frac (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e002e3df958538e
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G010082P00AtanSeries.lo) = q11EdgeS003G010082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G010082P00AtanSeries.hi) = q11EdgeS003G010082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G010082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8b8f0e2555f99400 : q11EdgeS003G010082P00AtanPositive.lo = N3.frac (477807612669217325812214229901791982995318631393434369060858897788988774499511418131678770549693793498460675073805240792599098807278115203591321480431078558465714840211968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_460b31142f9bad67 : q11EdgeS003G010082P00AtanPositive.hi = N3.frac (477807612669540200827718588739360142123038098534802343638638933392576098826898267460883039162151213224029881739486977507213809560606208392800651905721548429356805853719670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P00AtanPositive_exact : atanP q11EdgeS003G010082P00AtanMagnitude = q11EdgeS003G010082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G010082P00AtanMagnitude q11EdgeS003G010082P00AtanReduced q11EdgeS003G010082P00AtanShifted q11EdgeS003G010082P00AtanPositive
    q11EdgeS003G010082P00AtanReduced_exact q11EdgeS003G010082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P00AtanMagnitude = N3.frac (672463381766283253959) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (1 : Int) * 76029228012500000000 < (672463381766283253959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596434153753783253958 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G010082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G010082P00AtanShifted.lo = N3.frac (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_683011411baf825e
  have hBridge24 : q11EdgeS003G010082P00AtanShifted.hi = N3.frac (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e002e3df958538e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1934075606068354256060288752138915206794190696512667954008417954015183345149324338930864063732388572175120113687729576337758712708426088806839374151495228107467 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (477807612669217325812214229901791982995318631393434369060858897788988774499511418131678770549693793498460675073805240792599098807278115203591321480431078558465714840211968673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P00AtanShifted.hi) = N3.frac (477807612669217325812214229901791982995318631393434369060858897788988774499511418131678770549693793498460675073805240792599098807278115203591321480431078558465714840211968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1934075606051426306533309604238205959577523331399820621095987832554867344388672916852938414585844176219380818757811388593720385660624060844610720024872695846197 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (477807612669540200827718588739360142123038098534802343638638933392576098826898267460883039162151213224029881739486977507213809560606208392800651905721548429356805853719670111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P00AtanShifted.lo) = N3.frac (477807612669540200827718588739360142123038098534802343638638933392576098826898267460883039162151213224029881739486977507213809560606208392800651905721548429356805853719670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G010082P00AtanPositive.lo = N3.frac (477807612669217325812214229901791982995318631393434369060858897788988774499511418131678770549693793498460675073805240792599098807278115203591321480431078558465714840211968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b8f0e2555f99400
  have hBridge46 : q11EdgeS003G010082P00AtanPositive.hi = N3.frac (477807612669540200827718588739360142123038098534802343638638933392576098826898267460883039162151213224029881739486977507213809560606208392800651905721548429356805853719670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_460b31142f9bad67
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (477807612669217325812214229901791982995318631393434369060858897788988774499511418131678770549693793498460675073805240792599098807278115203591321480431078558465714840211968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (477807612669217325812214229901791982995318631393434369060858897788988774499511418131678770549693793498460675073805240792599098807278115203591321480431078558465714840211968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P00AtanShifted.hi) = q11EdgeS003G010082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (477807612669540200827718588739360142123038098534802343638638933392576098826898267460883039162151213224029881739486977507213809560606208392800651905721548429356805853719670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (477807612669540200827718588739360142123038098534802343638638933392576098826898267460883039162151213224029881739486977507213809560606208392800651905721548429356805853719670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P00AtanShifted.lo) = q11EdgeS003G010082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G010082P00AtanValue_exact : atanI q11EdgeS003G010082P00AtanArgument = q11EdgeS003G010082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G010082P00AtanArgument q11EdgeS003G010082P00AtanMagnitude q11EdgeS003G010082P00AtanPositive q11EdgeS003G010082P00AtanValue
    q11EdgeS003G010082P00AtanMagnitude_exact q11EdgeS003G010082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P00AtanArgument = N3.frac (672463381766283253959) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (0 : Int) * 76029228012500000000 ≤ (672463381766283253959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 672463381766283253959 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G010082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P00AtanPositive.lo = N3.frac (477807612669217325812214229901791982995318631393434369060858897788988774499511418131678770549693793498460675073805240792599098807278115203591321480431078558465714840211968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b8f0e2555f99400
  have hBridge10 : q11EdgeS003G010082P00AtanPositive.hi = N3.frac (477807612669540200827718588739360142123038098534802343638638933392576098826898267460883039162151213224029881739486977507213809560606208392800651905721548429356805853719670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_460b31142f9bad67
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1603322849732 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (477807612669217325812214229901791982995318631393434369060858897788988774499511418131678770549693793498460675073805240792599098807278115203591321480431078558465714840211968673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 121261139506556025562383839288346224432025158915615169137755218061018874190814290630791915457715649691653542693771194094644632567452810604437059968481785848901416527748661248 rfl
  have hInt13 : (477807612669217325812214229901791982995318631393434369060858897788988774499511418131678770549693793498460675073805240792599098807278115203591321480431078558465714840211968673 : Int) * 1099511627776 < ((1603322849732 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 206405260343847775625936449364096450704860709893295616289522247885404118829293632313023420784107356439150214387397569013378014812790317240201125643214751751098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G010082P00AtanPositive.lo) = N3.frac (1603322849732) 1099511627776 := root129_rdn_cert (1603322849732 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1603322849734 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (477807612669540200827718588739360142123038098534802343638638933392576098826898267460883039162151213224029881739486977507213809560606208392800651905721548429356805853719670111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 148599573521551047491841374502527148583986525517817650686011388280154923580145444577579053165342272685525557453285420053804937044979737077965759720133288127319828135344603135 rfl
  have hInt17 : (477807612669540200827718588739360142123038098534802343638638933392576098826898267460883039162151213224029881739486977507213809560606208392800651905721548429356805853719670111 : Int) * 1099511627776 ≤ (1603322849734 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179066826328852753696478914149915526552899343291093134741266077666268069439962478366236283076480733445278199627883343054217710335263390766672425891563249472680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G010082P00AtanPositive.hi) = N3.frac (1603322849734) 1099511627776 := root129_rup_cert (1603322849734 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G010082P00AtanValue.lo = N3.frac (400830712433) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G010082P00AtanValue.hi = N3.frac (801661424867) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1603322849732 : Int) * 274877906944 = (400830712433 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G010082P00AtanPositive.lo) = q11EdgeS003G010082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1603322849734 : Int) * 549755813888 = (801661424867 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G010082P00AtanPositive.hi) = q11EdgeS003G010082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G010082P00 : EV := ⟨⟨((-172343478171 : Rat) / 1099511627776), ((-21542934771 : Rat) / 137438953472)⟩, ⟨((837245095101 : Rat) / 1099511627776), ((1674490190203 : Rat) / 2199023255552)⟩, ⟨((400830712433 : Rat) / 274877906944), ((801661424867 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G010082P00AtU_exact : edge q11EdgeS003G010082P00U q11EdgeS003G010082Y = q11EdgeS003G010082P00 := by
  refine q11Edge082_exact q11EdgeS003G010082P00U q11EdgeS003G010082Y q11EdgeS003G010082P00LogArgument q11EdgeS003G010082P00AtanArgument q11EdgeS003G010082P00LogValue q11EdgeS003G010082P00AtanValue q11EdgeS003G010082P00
    q11EdgeS003G010082P00LogArgument_exact q11EdgeS003G010082P00AtanArgument_exact q11EdgeS003G010082P00LogValue_exact q11EdgeS003G010082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P00U = N3.frac (672463381766283253959) (316027281943320205000) := rfl
  have hBridge5 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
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
  have hInt17 : 0 < (316027281943320205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316027281943320204999 rfl
  have hInt18 : (0 : Int) * 316027281943320205000 ≤ (672463381766283253959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 672463381766283253959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G010082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63205456388664041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63205456388664040 rfl
  have hInt22 : (0 : Int) * 63205456388664041 ≤ (15205845602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15205845602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G010082P00LogValue.lo = N3.frac (837245095101) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G010082P00LogValue.hi = N3.frac (1674490190203) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (837245095101 : Int) * (1099511627776 : Int) = (837245095101 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P00LogValue.lo) = N3.frac (837245095101) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1674490190203 : Int) * (2199023255552 : Int) = (1674490190203 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P00LogValue.hi) = N3.frac (1674490190203) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G010082P00AtanValue.lo = N3.frac (400830712433) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G010082P00AtanValue.hi = N3.frac (801661424867) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((837245095101 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-262266532675 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P00LogValue.lo) - (1 : Rat)) = N3.frac (-262266532675) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13899026847644995646781600563200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (672463381766283253959 : Int) * (-262266532675 : Int) * (13899026847644995646781600563200 : Int) = (-7054585579469917049509735864413 : Int) * 316027281943320205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P00LogValue.lo) - (1 : Rat))) = N3.frac (-7054585579469917049509735864413) (13899026847644995646781600563200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (542930736236132642452406272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15205845602500000 : Int) * (400830712433 : Int) * (542930736236132642452406272 : Int) = (190467810187383597683828125 : Int) * 63205456388664041 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G010082Y * q11EdgeS003G010082P00AtanValue.lo) = N3.frac (190467810187383597683828125) (542930736236132642452406272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13899026847644995646781600563200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (542930736236132642452406272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13899026847644995646781600563200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7054585579469917049509735864413 : Int) * 542930736236132642452406272 + (190467810187383597683828125 : Int) * 13899026847644995646781600563200) * (13899026847644995646781600563200 : Int) = (-2178609638672896948803735864413 : Int) * 13899026847644995646781600563200 * 542930736236132642452406272 := rfl
  have hBridge57 : ((q11EdgeS003G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P00AtanValue.lo)) = N3.frac (-2178609638672896948803735864413) (13899026847644995646781600563200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1674490190203 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-524533065349 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P00LogValue.hi) - (1 : Rat)) = N3.frac (-524533065349) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (23963839392491371804795863040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (672463381766283253959 : Int) * (-524533065349 : Int) * (23963839392491371804795863040000 : Int) = (-12163078585269772037714500343679 : Int) * 316027281943320205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P00LogValue.hi) - (1 : Rat))) = N3.frac (-12163078585269772037714500343679) (23963839392491371804795863040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15205845602500000 : Int) * (801661424867 : Int) * (1085861472472265284904812544 : Int) = (380935620375242378042734375 : Int) * 63205456388664041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G010082Y * q11EdgeS003G010082P00AtanValue.hi) = N3.frac (380935620375242378042734375) (1085861472472265284904812544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (23963839392491371804795863040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12163078585269772037714500343679 : Int) * 1085861472472265284904812544 + (380935620375242378042734375 : Int) * 23963839392491371804795863040000) * (694951342382249782339080028160000 : Int) = (-108930481932668267146370509966691 : Int) * 23963839392491371804795863040000 * 1085861472472265284904812544 := rfl
  have hBridge77 : ((q11EdgeS003G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P00AtanValue.hi)) = N3.frac (-108930481932668267146370509966691) (694951342382249782339080028160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13899026847644995646781600563200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-172343478171 : Int) * 13899026847644995646781600563200 ≤ (-2178609638672896948803735864413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9528125415795446837612445171712 rfl
  have hInt80 : (-2178609638672896948803735864413 : Int) * 1099511627776 < ((-172343478171 : Int)+1) * 13899026847644995646781600563200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4370901431849548809169155391487 rfl
  have hBridge81 : (rdn ((q11EdgeS003G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P00AtanValue.lo))) = N3.frac (-172343478171) 1099511627776 := root129_rdn_cert (-172343478171 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (694951342382249782339080028160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-172343478168 : Int)-1) * 694951342382249782339080028160000 < (-108930481932668267146370509966691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160264974533178724857212288630783 rfl
  have hInt84 : (-108930481932668267146370509966691 : Int) * 1099511627776 ≤ (-172343478168 : Int) * 694951342382249782339080028160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 534686367849071057481867739529216 rfl
  have hBridge85 : (rup ((q11EdgeS003G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P00AtanValue.hi))) = N3.frac (-172343478168) 1099511627776 := root129_rup_cert (-172343478168 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G010082P00.g.lo = N3.frac (-172343478171) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-172343478171 : Int) * 1099511627776 = (-172343478171 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P00AtanValue.lo))) = q11EdgeS003G010082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G010082P00.g.hi = N3.frac (-21542934771) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-172343478168 : Int) * 137438953472 = (-21542934771 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P00AtanValue.hi))) = q11EdgeS003G010082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G010082P00.l.lo = N3.frac (837245095101) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (837245095101 : Int) * 1099511627776 = (837245095101 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P00LogValue.lo) = q11EdgeS003G010082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G010082P00.l.hi = N3.frac (1674490190203) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1674490190203 : Int) * 2199023255552 = (1674490190203 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P00LogValue.hi) = q11EdgeS003G010082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G010082P00.a.lo = N3.frac (400830712433) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (400830712433 : Int) * 274877906944 = (400830712433 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G010082P00AtanValue.lo = q11EdgeS003G010082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G010082P00.a.hi = N3.frac (801661424867) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (801661424867 : Int) * 549755813888 = (801661424867 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G010082P00AtanValue.hi = q11EdgeS003G010082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G010082P00_exact : edge (q11EdgeS003G010082X - pinnedEdge 0) q11EdgeS003G010082Y = q11EdgeS003G010082P00 := by
  rw [q11EdgeS003G010082P00U_exact]
  exact q11EdgeS003G010082P00AtU_exact

end Li2Lean.P0.Q11Data
end
