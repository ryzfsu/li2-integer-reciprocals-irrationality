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
def q11EdgeS003G010082E0U : Rat := ((751470202252113305209 : Rat) / 316027281943320205000)
def q11EdgeS003G010082E0LogArgument : Rat := ((570487908385008791548307133099406386533681 : Rat) / 99873242932482800886878219161242025000000)
def q11EdgeS003G010082E0AtanArgument : Rat := ((751470202252113305209 : Rat) / 76029228012500000000)
theorem q11EdgeS003G010082E0U_exact : q11EdgeS003G010082X = q11EdgeS003G010082E0U := by
  have hBridge1 : q11EdgeS003G010082X = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hBridge2 : q11EdgeS003G010082E0U = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751470202252113305209 : Int) * 316027281943320205000 = (751470202252113305209 : Int) * 316027281943320205000 := rfl
  have hBridge6 : q11EdgeS003G010082X = q11EdgeS003G010082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G010082E0LogArgument_exact : q11EdgeS003G010082E0U ^ 2 + q11EdgeS003G010082Y ^ 2 = q11EdgeS003G010082E0LogArgument := by
  have hBridge1 : q11EdgeS003G010082E0U = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hInt2 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751470202252113305209 : Int) * (751470202252113305209 : Int) * (99873242932482800886878219161242025000000 : Int) = (564707464872832076848150883099406386533681 : Int) * 316027281943320205000 * 316027281943320205000 := rfl
  have hBridge6 : (q11EdgeS003G010082E0U * q11EdgeS003G010082E0U) = N3.frac (564707464872832076848150883099406386533681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082E0U ^ 2) = (q11EdgeS003G010082E0U * q11EdgeS003G010082E0U) := pow_two q11EdgeS003G010082E0U
  have hBridge8 : (q11EdgeS003G010082E0U ^ 2) = N3.frac (564707464872832076848150883099406386533681) (99873242932482800886878219161242025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((564707464872832076848150883099406386533681 : Int) * 3994929717299312035475128766449681 + (231217740487068588006250000000000 : Int) * 99873242932482800886878219161242025000000) * (99873242932482800886878219161242025000000 : Int) = (570487908385008791548307133099406386533681 : Int) * 99873242932482800886878219161242025000000 * 3994929717299312035475128766449681 := rfl
  have hBridge21 : ((q11EdgeS003G010082E0U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = N3.frac (570487908385008791548307133099406386533681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G010082E0LogArgument = N3.frac (570487908385008791548307133099406386533681) (99873242932482800886878219161242025000000) := rfl
  have hInt23 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (570487908385008791548307133099406386533681 : Int) * 99873242932482800886878219161242025000000 = (570487908385008791548307133099406386533681 : Int) * 99873242932482800886878219161242025000000 := rfl
  have hBridge26 : ((q11EdgeS003G010082E0U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = q11EdgeS003G010082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G010082E0AtanArgument_exact : q11EdgeS003G010082E0U / q11EdgeS003G010082Y = q11EdgeS003G010082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G010082E0U = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hBridge2 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15205845602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751470202252113305209 : Int) * 63205456388664041 * (76029228012500000000 : Int) = (751470202252113305209 : Int) * 316027281943320205000 * (15205845602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G010082E0U / q11EdgeS003G010082Y) = N3.frac (751470202252113305209) (76029228012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G010082E0AtanArgument = N3.frac (751470202252113305209) (76029228012500000000) := rfl
  have hInt10 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (751470202252113305209 : Int) * 76029228012500000000 = (751470202252113305209 : Int) * 76029228012500000000 := rfl
  have hBridge13 : (q11EdgeS003G010082E0U / q11EdgeS003G010082Y) = q11EdgeS003G010082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G010082E0LogK : Int := 3
def q11EdgeS003G010082E0LogDown : Rat := ((785067739813 : Rat) / 1099511627776)
def q11EdgeS003G010082E0LogUp : Rat := ((392533869907 : Rat) / 549755813888)
def q11EdgeS003G010082E0LogY : Rat := ((-314443887963 : Rat) / 1884579367589)
theorem q11EdgeS003G010082E0LogK_exact : logRed q11EdgeS003G010082E0LogArgument = q11EdgeS003G010082E0LogK := by
  have hBridge1 : q11EdgeS003G010082E0LogArgument = N3.frac (570487908385008791548307133099406386533681) (99873242932482800886878219161242025000000) := rfl
  have hInt2 : (99873242932482800886878219161242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9428821268192691944805314590337204263279 : Int) * 570487908385008791548307133099406386533681 + (53858554762897942710680119494728936150325 : Int) * 99873242932482800886878219161242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G010082E0LogArgument.num = (570487908385008791548307133099406386533681 : Int) ∧ q11EdgeS003G010082E0LogArgument.den = (99873242932482800886878219161242025000000 : Nat) := N3.canonical hInt2 (-9428821268192691944805314590337204263279) (53858554762897942710680119494728936150325) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 570487908385008791548307133099406386533681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (570487908385008791548307133099406386533681 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 570487908385008791548307133099406386533681 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (570487908385008791548307133099406386533681 : Int) * 1 * (399492971729931203547512876644968100000000 : Int) = (570487908385008791548307133099406386533681 : Int) * 99873242932482800886878219161242025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G010082E0LogArgument / pow2z (2 : Int)) = N3.frac (570487908385008791548307133099406386533681) (399492971729931203547512876644968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (399492971729931203547512876644968100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399492971729931203547512876644968099999999 rfl
  have hInt41 : (4 : Int) * 399492971729931203547512876644968100000000 < (570487908385008791548307133099406386533681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113491838235301560454869892718346759601042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G010082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G010082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G010082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 570487908385008791548307133099406386533681 : Int) - (Nat.log2 99873242932482800886878219161242025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G010082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G010082E0LogDown_exact : rdn (q11EdgeS003G010082E0LogArgument / pow2z q11EdgeS003G010082E0LogK) = q11EdgeS003G010082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G010082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G010082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082E0LogArgument = N3.frac (570487908385008791548307133099406386533681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (798985943459862407095025753289936200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (570487908385008791548307133099406386533681 : Int) * 1 * (798985943459862407095025753289936200000000 : Int) = (570487908385008791548307133099406386533681 : Int) * 99873242932482800886878219161242025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082E0LogArgument / pow2z q11EdgeS003G010082E0LogK) = N3.frac (570487908385008791548307133099406386533681) (798985943459862407095025753289936200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (798985943459862407095025753289936200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (785067739813 : Int) * 798985943459862407095025753289936200000000 ≤ (570487908385008791548307133099406386533681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 534986489292284000962242664007911959123456 rfl
  have hInt18 : (570487908385008791548307133099406386533681 : Int) * 1099511627776 < ((785067739813 : Int)+1) * 798985943459862407095025753289936200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263999454167578406132783089282024240876543 rfl
  have hBridge19 : (rdn (q11EdgeS003G010082E0LogArgument / pow2z q11EdgeS003G010082E0LogK)) = N3.frac (785067739813) 1099511627776 := root129_rdn_cert (785067739813 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082E0LogDown = N3.frac (785067739813) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (785067739813 : Int) * 1099511627776 = (785067739813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G010082E0LogArgument / pow2z q11EdgeS003G010082E0LogK)) = q11EdgeS003G010082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082E0LogUp_exact : rup (q11EdgeS003G010082E0LogArgument / pow2z q11EdgeS003G010082E0LogK) = q11EdgeS003G010082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G010082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G010082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082E0LogArgument = N3.frac (570487908385008791548307133099406386533681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (798985943459862407095025753289936200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (570487908385008791548307133099406386533681 : Int) * 1 * (798985943459862407095025753289936200000000 : Int) = (570487908385008791548307133099406386533681 : Int) * 99873242932482800886878219161242025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082E0LogArgument / pow2z q11EdgeS003G010082E0LogK) = N3.frac (570487908385008791548307133099406386533681) (798985943459862407095025753289936200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (798985943459862407095025753289936200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((785067739814 : Int)-1) * 798985943459862407095025753289936200000000 < (570487908385008791548307133099406386533681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 534986489292284000962242664007911959123455 rfl
  have hInt18 : (570487908385008791548307133099406386533681 : Int) * 1099511627776 ≤ (785067739814 : Int) * 798985943459862407095025753289936200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263999454167578406132783089282024240876544 rfl
  have hBridge19 : (rup (q11EdgeS003G010082E0LogArgument / pow2z q11EdgeS003G010082E0LogK)) = N3.frac (785067739814) 1099511627776 := root129_rup_cert (785067739814 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082E0LogUp = N3.frac (392533869907) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (785067739814 : Int) * 549755813888 = (392533869907 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G010082E0LogArgument / pow2z q11EdgeS003G010082E0LogK)) = q11EdgeS003G010082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082E0LogY_exact : logCoordinate q11EdgeS003G010082E0LogDown = q11EdgeS003G010082E0LogY := by
  have hBridge1 : q11EdgeS003G010082E0LogDown = N3.frac (785067739813) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((785067739813 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-314443887963 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G010082E0LogDown - (1 : Rat)) = N3.frac (-314443887963) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((785067739813 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1884579367589 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G010082E0LogDown + (1 : Rat)) = N3.frac (1884579367589) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-314443887963 : Int) * 1099511627776 * (1884579367589 : Int) = (-314443887963 : Int) * 1099511627776 * (1884579367589 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G010082E0LogDown - (1 : Rat)) / (q11EdgeS003G010082E0LogDown + (1 : Rat))) = N3.frac (-314443887963) (1884579367589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G010082E0LogDown = ((q11EdgeS003G010082E0LogDown - (1 : Rat)) / (q11EdgeS003G010082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G010082E0LogDown = N3.frac (-314443887963) (1884579367589) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G010082E0LogY = N3.frac (-314443887963) (1884579367589) := rfl
  have hInt23 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-314443887963 : Int) * 1884579367589 = (-314443887963 : Int) * 1884579367589 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G010082E0LogDown = q11EdgeS003G010082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G010082E0LogH0 : Rat := ((219626458733363620279566047283766835226783354318212256163479767746042956951075306581178623082205482142512598158841550556783532 : Rat) / 217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385)
def q11EdgeS003G010082E0LogH1 : Rat := ((62303941990472489435810107961652472151168061315817320095605874953545999665661512129327703834015535489 : Rat) / 183779659005977636459376012918440537484111221878840131883759643553455907817101299756183058216376203555)
def q11EdgeS003G010082E0LogH2 : Rat := ((3519784547788430961452238651663111351869981915023883554408020008047256235872 : Rat) / 17248340712886465628537163231384827508560007416920743909721977514133393094985)
def q11EdgeS003G010082E0LogH3 : Rat := ((141828438968023738144000346787846907095151610290375 : Rat) / 971288962957995592308111348347070135104396967762557)
def q11EdgeS003G010082E0LogH4 : Rat := ((39957907948259296287006452 : Rat) / 351612299881473363183619179)
def q11EdgeS003G010082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082E0LogP1 : Rat := ((98874958677287696289369 : Rat) / 3551639392742155183672921)
def q11EdgeS003G010082E0LogP2 : Rat := ((9776257453435349507774854987964542691382418161 : Rat) / 12614142376077864835170277251260651105251908672241)
def q11EdgeS003G010082E0LogP3 : Rat := ((966627051726946027265560456509783937347558419759661043234886016830409 : Rat) / 44800884968536274359836787613986564957298720563430503661615526010736085961)
def q11EdgeS003G010082E0LogP4 : Rat := ((95575209795850224949277144238084980096342198279998717254832873129839676579342666151862621921 : Rat) / 159116587883963321609849361834147651501394997297697083882042981431563556551602856931760223563962081)
def q11EdgeS003G010082E0LogP5 : Rat := ((9449994919137793231154861867293612037276300381250423514759415294298376888999246847890171288788783589091519058657849 : Rat) / 565124741567403258619137123826330259892118923718069014769719242033073258281488285815174713176268831794504963830500750508601)
def q11EdgeS003G010082E0LogP6 : Rat := ((934367857130327990672199122433713366657588110513136434739676273685989835392898058102547740127416482598750048444921551015629180010667107281 : Rat) / 2007119293964019492836959112486736925463119406576748079937375777115382557351855038408171236986692494796525367962876724977935086651724513761981293521)
theorem q11EdgeS003G010082E0LogH6_exact : hsum (q11EdgeS003G010082E0LogY ^ 2) 6 0 = q11EdgeS003G010082E0LogH6 := by
  have hBridge1 : q11EdgeS003G010082E0LogY = N3.frac (-314443887963) (1884579367589) := rfl
  have hInt2 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-314443887963 : Int) * (-314443887963 : Int) * (3551639392742155183672921 : Int) = (98874958677287696289369 : Int) * 1884579367589 * 1884579367589 := rfl
  have hBridge6 : (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) = N3.frac (98874958677287696289369) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082E0LogY ^ 2) = (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) := pow_two q11EdgeS003G010082E0LogY
  have hBridge8 : (q11EdgeS003G010082E0LogY ^ 2) = N3.frac (98874958677287696289369) (3551639392742155183672921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G010082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G010082E0LogH5_exact : hsum (q11EdgeS003G010082E0LogY ^ 2) 5 1 = q11EdgeS003G010082E0LogH5 := by
  have hBridge1 : q11EdgeS003G010082E0LogY = N3.frac (-314443887963) (1884579367589) := rfl
  have hInt2 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-314443887963 : Int) * (-314443887963 : Int) * (3551639392742155183672921 : Int) = (98874958677287696289369 : Int) * 1884579367589 * 1884579367589 := rfl
  have hBridge6 : (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) = N3.frac (98874958677287696289369) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082E0LogY ^ 2) = (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) := pow_two q11EdgeS003G010082E0LogY
  have hBridge8 : (q11EdgeS003G010082E0LogY ^ 2) = N3.frac (98874958677287696289369) (3551639392742155183672921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98874958677287696289369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3551639392742155183672921 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH6)) = q11EdgeS003G010082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082E0LogY ^ 2) 5 0 q11EdgeS003G010082E0LogH6 q11EdgeS003G010082E0LogH5 q11EdgeS003G010082E0LogH6_exact hBridge32
theorem q11EdgeS003G010082E0LogH4_exact : hsum (q11EdgeS003G010082E0LogY ^ 2) 4 2 = q11EdgeS003G010082E0LogH4 := by
  have hBridge1 : q11EdgeS003G010082E0LogY = N3.frac (-314443887963) (1884579367589) := rfl
  have hInt2 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-314443887963 : Int) * (-314443887963 : Int) * (3551639392742155183672921 : Int) = (98874958677287696289369 : Int) * 1884579367589 * 1884579367589 := rfl
  have hBridge6 : (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) = N3.frac (98874958677287696289369) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082E0LogY ^ 2) = (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) := pow_two q11EdgeS003G010082E0LogY
  have hBridge8 : (q11EdgeS003G010082E0LogY ^ 2) = N3.frac (98874958677287696289369) (3551639392742155183672921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082E0LogH4 = N3.frac (39957907948259296287006452) (351612299881473363183619179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39068033320163707020402131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98874958677287696289369 : Int) * (1 : Int) * (39068033320163707020402131 : Int) = (98874958677287696289369 : Int) * 3551639392742155183672921 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH5) = N3.frac (98874958677287696289369) (39068033320163707020402131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39068033320163707020402131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (351612299881473363183619179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39068033320163707020402131 + (98874958677287696289369 : Int) * 9) * (351612299881473363183619179 : Int) = (39957907948259296287006452 : Int) * 9 * 39068033320163707020402131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH5)) = N3.frac (39957907948259296287006452) (351612299881473363183619179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (351612299881473363183619179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (351612299881473363183619179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39957907948259296287006452 : Int) * 351612299881473363183619179 = (39957907948259296287006452 : Int) * 351612299881473363183619179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH5)) = q11EdgeS003G010082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082E0LogY ^ 2) 4 1 q11EdgeS003G010082E0LogH5 q11EdgeS003G010082E0LogH4 q11EdgeS003G010082E0LogH5_exact hBridge32
theorem q11EdgeS003G010082E0LogH3_exact : hsum (q11EdgeS003G010082E0LogY ^ 2) 3 3 = q11EdgeS003G010082E0LogH3 := by
  have hBridge1 : q11EdgeS003G010082E0LogY = N3.frac (-314443887963) (1884579367589) := rfl
  have hInt2 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-314443887963 : Int) * (-314443887963 : Int) * (3551639392742155183672921 : Int) = (98874958677287696289369 : Int) * 1884579367589 * 1884579367589 := rfl
  have hBridge6 : (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) = N3.frac (98874958677287696289369) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082E0LogY ^ 2) = (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) := pow_two q11EdgeS003G010082E0LogY
  have hBridge8 : (q11EdgeS003G010082E0LogY ^ 2) = N3.frac (98874958677287696289369) (3551639392742155183672921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082E0LogH3 = N3.frac (141828438968023738144000346787846907095151610290375) (971288962957995592308111348347070135104396967762557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082E0LogH4 = N3.frac (39957907948259296287006452) (351612299881473363183619179) := rfl
  have hInt19 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (351612299881473363183619179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (138755566136856513186873049763867162157770995394651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98874958677287696289369 : Int) * (39957907948259296287006452 : Int) * (138755566136856513186873049763867162157770995394651 : Int) = (438981833023889279589613860568534991054373556532 : Int) * 3551639392742155183672921 * 351612299881473363183619179 := rfl
  have hBridge23 : ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH4) = N3.frac (438981833023889279589613860568534991054373556532) (138755566136856513186873049763867162157770995394651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138755566136856513186873049763867162157770995394651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (971288962957995592308111348347070135104396967762557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 138755566136856513186873049763867162157770995394651 + (438981833023889279589613860568534991054373556532 : Int) * 7) * (971288962957995592308111348347070135104396967762557 : Int) = (141828438968023738144000346787846907095151610290375 : Int) * 7 * 138755566136856513186873049763867162157770995394651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH4)) = N3.frac (141828438968023738144000346787846907095151610290375) (971288962957995592308111348347070135104396967762557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (971288962957995592308111348347070135104396967762557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (971288962957995592308111348347070135104396967762557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141828438968023738144000346787846907095151610290375 : Int) * 971288962957995592308111348347070135104396967762557 = (141828438968023738144000346787846907095151610290375 : Int) * 971288962957995592308111348347070135104396967762557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH4)) = q11EdgeS003G010082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082E0LogY ^ 2) 3 2 q11EdgeS003G010082E0LogH4 q11EdgeS003G010082E0LogH3 q11EdgeS003G010082E0LogH4_exact hBridge32
theorem q11EdgeS003G010082E0LogH2_exact : hsum (q11EdgeS003G010082E0LogY ^ 2) 2 4 = q11EdgeS003G010082E0LogH2 := by
  have hBridge1 : q11EdgeS003G010082E0LogY = N3.frac (-314443887963) (1884579367589) := rfl
  have hInt2 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-314443887963 : Int) * (-314443887963 : Int) * (3551639392742155183672921 : Int) = (98874958677287696289369 : Int) * 1884579367589 * 1884579367589 := rfl
  have hBridge6 : (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) = N3.frac (98874958677287696289369) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082E0LogY ^ 2) = (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) := pow_two q11EdgeS003G010082E0LogY
  have hBridge8 : (q11EdgeS003G010082E0LogY ^ 2) = N3.frac (98874958677287696289369) (3551639392742155183672921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082E0LogH2 = N3.frac (3519784547788430961452238651663111351869981915023883554408020008047256235872) (17248340712886465628537163231384827508560007416920743909721977514133393094985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082E0LogH3 = N3.frac (141828438968023738144000346787846907095151610290375) (971288962957995592308111348347070135104396967762557) := rfl
  have hInt19 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (971288962957995592308111348347070135104396967762557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3449668142577293125707432646276965501712001483384148781944395502826678618997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98874958677287696289369 : Int) * (141828438968023738144000346787846907095151610290375 : Int) * (3449668142577293125707432646276965501712001483384148781944395502826678618997 : Int) = (14023281042227567148961201077229170031596086327946954492724901044115523375 : Int) * 3551639392742155183672921 * 971288962957995592308111348347070135104396967762557 := rfl
  have hBridge23 : ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH3) = N3.frac (14023281042227567148961201077229170031596086327946954492724901044115523375) (3449668142577293125707432646276965501712001483384148781944395502826678618997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3449668142577293125707432646276965501712001483384148781944395502826678618997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17248340712886465628537163231384827508560007416920743909721977514133393094985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3449668142577293125707432646276965501712001483384148781944395502826678618997 + (14023281042227567148961201077229170031596086327946954492724901044115523375 : Int) * 5) * (17248340712886465628537163231384827508560007416920743909721977514133393094985 : Int) = (3519784547788430961452238651663111351869981915023883554408020008047256235872 : Int) * 5 * 3449668142577293125707432646276965501712001483384148781944395502826678618997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH3)) = N3.frac (3519784547788430961452238651663111351869981915023883554408020008047256235872) (17248340712886465628537163231384827508560007416920743909721977514133393094985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17248340712886465628537163231384827508560007416920743909721977514133393094985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17248340712886465628537163231384827508560007416920743909721977514133393094985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3519784547788430961452238651663111351869981915023883554408020008047256235872 : Int) * 17248340712886465628537163231384827508560007416920743909721977514133393094985 = (3519784547788430961452238651663111351869981915023883554408020008047256235872 : Int) * 17248340712886465628537163231384827508560007416920743909721977514133393094985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH3)) = q11EdgeS003G010082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082E0LogY ^ 2) 2 3 q11EdgeS003G010082E0LogH3 q11EdgeS003G010082E0LogH2 q11EdgeS003G010082E0LogH3_exact hBridge32
theorem q11EdgeS003G010082E0LogH1_exact : hsum (q11EdgeS003G010082E0LogY ^ 2) 1 5 = q11EdgeS003G010082E0LogH1 := by
  have hBridge1 : q11EdgeS003G010082E0LogY = N3.frac (-314443887963) (1884579367589) := rfl
  have hInt2 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-314443887963 : Int) * (-314443887963 : Int) * (3551639392742155183672921 : Int) = (98874958677287696289369 : Int) * 1884579367589 * 1884579367589 := rfl
  have hBridge6 : (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) = N3.frac (98874958677287696289369) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082E0LogY ^ 2) = (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) := pow_two q11EdgeS003G010082E0LogY
  have hBridge8 : (q11EdgeS003G010082E0LogY ^ 2) = N3.frac (98874958677287696289369) (3551639392742155183672921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082E0LogH1 = N3.frac (62303941990472489435810107961652472151168061315817320095605874953545999665661512129327703834015535489) (183779659005977636459376012918440537484111221878840131883759643553455907817101299756183058216376203555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082E0LogH2 = N3.frac (3519784547788430961452238651663111351869981915023883554408020008047256235872) (17248340712886465628537163231384827508560007416920743909721977514133393094985) := rfl
  have hInt19 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17248340712886465628537163231384827508560007416920743909721977514133393094985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61259886335325878819792004306146845828037073959613377294586547851151969272367099918727686072125401185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98874958677287696289369 : Int) * (3519784547788430961452238651663111351869981915023883554408020008047256235872 : Int) * (61259886335325878819792004306146845828037073959613377294586547851151969272367099918727686072125401185 : Int) = (348018551715536872006034551835208774376995785401314267006442367464676797764804070200005920630044768 : Int) * 3551639392742155183672921 * 17248340712886465628537163231384827508560007416920743909721977514133393094985 := rfl
  have hBridge23 : ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH2) = N3.frac (348018551715536872006034551835208774376995785401314267006442367464676797764804070200005920630044768) (61259886335325878819792004306146845828037073959613377294586547851151969272367099918727686072125401185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61259886335325878819792004306146845828037073959613377294586547851151969272367099918727686072125401185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (183779659005977636459376012918440537484111221878840131883759643553455907817101299756183058216376203555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61259886335325878819792004306146845828037073959613377294586547851151969272367099918727686072125401185 + (348018551715536872006034551835208774376995785401314267006442367464676797764804070200005920630044768 : Int) * 3) * (183779659005977636459376012918440537484111221878840131883759643553455907817101299756183058216376203555 : Int) = (62303941990472489435810107961652472151168061315817320095605874953545999665661512129327703834015535489 : Int) * 3 * 61259886335325878819792004306146845828037073959613377294586547851151969272367099918727686072125401185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH2)) = N3.frac (62303941990472489435810107961652472151168061315817320095605874953545999665661512129327703834015535489) (183779659005977636459376012918440537484111221878840131883759643553455907817101299756183058216376203555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (183779659005977636459376012918440537484111221878840131883759643553455907817101299756183058216376203555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183779659005977636459376012918440537484111221878840131883759643553455907817101299756183058216376203555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62303941990472489435810107961652472151168061315817320095605874953545999665661512129327703834015535489 : Int) * 183779659005977636459376012918440537484111221878840131883759643553455907817101299756183058216376203555 = (62303941990472489435810107961652472151168061315817320095605874953545999665661512129327703834015535489 : Int) * 183779659005977636459376012918440537484111221878840131883759643553455907817101299756183058216376203555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH2)) = q11EdgeS003G010082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082E0LogY ^ 2) 1 4 q11EdgeS003G010082E0LogH2 q11EdgeS003G010082E0LogH1 q11EdgeS003G010082E0LogH2_exact hBridge32
theorem q11EdgeS003G010082E0LogH0_exact : hsum (q11EdgeS003G010082E0LogY ^ 2) 0 6 = q11EdgeS003G010082E0LogH0 := by
  have hBridge1 : q11EdgeS003G010082E0LogY = N3.frac (-314443887963) (1884579367589) := rfl
  have hInt2 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-314443887963 : Int) * (-314443887963 : Int) * (3551639392742155183672921 : Int) = (98874958677287696289369 : Int) * 1884579367589 * 1884579367589 := rfl
  have hBridge6 : (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) = N3.frac (98874958677287696289369) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082E0LogY ^ 2) = (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) := pow_two q11EdgeS003G010082E0LogY
  have hBridge8 : (q11EdgeS003G010082E0LogY ^ 2) = N3.frac (98874958677287696289369) (3551639392742155183672921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082E0LogH0 = N3.frac (219626458733363620279566047283766835226783354318212256163479767746042956951075306581178623082205482142512598158841550556783532) (217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082E0LogH1 = N3.frac (62303941990472489435810107961652472151168061315817320095605874953545999665661512129327703834015535489) (183779659005977636459376012918440537484111221878840131883759643553455907817101299756183058216376203555) := rfl
  have hInt19 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (183779659005977636459376012918440537484111221878840131883759643553455907817101299756183058216376203555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98874958677287696289369 : Int) * (62303941990472489435810107961652472151168061315817320095605874953545999665661512129327703834015535489 : Int) * (217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385 : Int) = (2053433229913365711198254610629685168317568686755685477137859563309752512702316542336358509341981901628187084098761610972147 : Int) * 3551639392742155183672921 * 183779659005977636459376012918440537484111221878840131883759643553455907817101299756183058216376203555 := rfl
  have hBridge23 : ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH1) = N3.frac (2053433229913365711198254610629685168317568686755685477137859563309752512702316542336358509341981901628187084098761610972147) (217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385 + (2053433229913365711198254610629685168317568686755685477137859563309752512702316542336358509341981901628187084098761610972147 : Int) * 1) * (217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385 : Int) = (219626458733363620279566047283766835226783354318212256163479767746042956951075306581178623082205482142512598158841550556783532 : Int) * 1 * 217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH1)) = N3.frac (219626458733363620279566047283766835226783354318212256163479767746042956951075306581178623082205482142512598158841550556783532) (217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (219626458733363620279566047283766835226783354318212256163479767746042956951075306581178623082205482142512598158841550556783532 : Int) * 217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385 = (219626458733363620279566047283766835226783354318212256163479767746042956951075306581178623082205482142512598158841550556783532 : Int) * 217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082E0LogY ^ 2) * q11EdgeS003G010082E0LogH1)) = q11EdgeS003G010082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082E0LogY ^ 2) 0 5 q11EdgeS003G010082E0LogH1 q11EdgeS003G010082E0LogH0 q11EdgeS003G010082E0LogH1_exact hBridge32
theorem q11EdgeS003G010082E0LogP0_exact : (q11EdgeS003G010082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G010082E0LogP0 := by
  have hBridge1 : q11EdgeS003G010082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G010082E0LogP1_exact : (q11EdgeS003G010082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G010082E0LogP1 := by
  have hBridge1 : q11EdgeS003G010082E0LogP1 = N3.frac (98874958677287696289369) (3551639392742155183672921) := rfl
  have hBridge2 : q11EdgeS003G010082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082E0LogY = N3.frac (-314443887963) (1884579367589) := rfl
  have hInt4 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-314443887963 : Int) * (-314443887963 : Int) * (3551639392742155183672921 : Int) = (98874958677287696289369 : Int) * 1884579367589 * 1884579367589 := rfl
  have hBridge8 : (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) = N3.frac (98874958677287696289369) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082E0LogY ^ 2) = (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) := pow_two q11EdgeS003G010082E0LogY
  have hBridge10 : (q11EdgeS003G010082E0LogY ^ 2) = N3.frac (98874958677287696289369) (3551639392742155183672921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (98874958677287696289369 : Int) * (3551639392742155183672921 : Int) = (98874958677287696289369 : Int) * 1 * 3551639392742155183672921 := rfl
  have hBridge15 : (q11EdgeS003G010082E0LogP0 * (q11EdgeS003G010082E0LogY ^ 2)) = N3.frac (98874958677287696289369) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98874958677287696289369 : Int) * 3551639392742155183672921 = (98874958677287696289369 : Int) * 3551639392742155183672921 := rfl
  have hBridge19 : (q11EdgeS003G010082E0LogP0 * (q11EdgeS003G010082E0LogY ^ 2)) = q11EdgeS003G010082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082E0LogY ^ 2) 0 q11EdgeS003G010082E0LogP0 q11EdgeS003G010082E0LogP1 q11EdgeS003G010082E0LogP0_exact hBridge19
theorem q11EdgeS003G010082E0LogP2_exact : (q11EdgeS003G010082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G010082E0LogP2 := by
  have hBridge1 : q11EdgeS003G010082E0LogP2 = N3.frac (9776257453435349507774854987964542691382418161) (12614142376077864835170277251260651105251908672241) := rfl
  have hBridge2 : q11EdgeS003G010082E0LogP1 = N3.frac (98874958677287696289369) (3551639392742155183672921) := rfl
  have hBridge3 : q11EdgeS003G010082E0LogY = N3.frac (-314443887963) (1884579367589) := rfl
  have hInt4 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-314443887963 : Int) * (-314443887963 : Int) * (3551639392742155183672921 : Int) = (98874958677287696289369 : Int) * 1884579367589 * 1884579367589 := rfl
  have hBridge8 : (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) = N3.frac (98874958677287696289369) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082E0LogY ^ 2) = (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) := pow_two q11EdgeS003G010082E0LogY
  have hBridge10 : (q11EdgeS003G010082E0LogY ^ 2) = N3.frac (98874958677287696289369) (3551639392742155183672921) := hBridge9.trans hBridge8
  have hInt11 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12614142376077864835170277251260651105251908672241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98874958677287696289369 : Int) * (98874958677287696289369 : Int) * (12614142376077864835170277251260651105251908672241 : Int) = (9776257453435349507774854987964542691382418161 : Int) * 3551639392742155183672921 * 3551639392742155183672921 := rfl
  have hBridge15 : (q11EdgeS003G010082E0LogP1 * (q11EdgeS003G010082E0LogY ^ 2)) = N3.frac (9776257453435349507774854987964542691382418161) (12614142376077864835170277251260651105251908672241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12614142376077864835170277251260651105251908672241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12614142376077864835170277251260651105251908672241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9776257453435349507774854987964542691382418161 : Int) * 12614142376077864835170277251260651105251908672241 = (9776257453435349507774854987964542691382418161 : Int) * 12614142376077864835170277251260651105251908672241 := rfl
  have hBridge19 : (q11EdgeS003G010082E0LogP1 * (q11EdgeS003G010082E0LogY ^ 2)) = q11EdgeS003G010082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082E0LogY ^ 2) 1 q11EdgeS003G010082E0LogP1 q11EdgeS003G010082E0LogP2 q11EdgeS003G010082E0LogP1_exact hBridge19
theorem q11EdgeS003G010082E0LogP3_exact : (q11EdgeS003G010082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G010082E0LogP3 := by
  have hBridge1 : q11EdgeS003G010082E0LogP3 = N3.frac (966627051726946027265560456509783937347558419759661043234886016830409) (44800884968536274359836787613986564957298720563430503661615526010736085961) := rfl
  have hBridge2 : q11EdgeS003G010082E0LogP2 = N3.frac (9776257453435349507774854987964542691382418161) (12614142376077864835170277251260651105251908672241) := rfl
  have hBridge3 : q11EdgeS003G010082E0LogY = N3.frac (-314443887963) (1884579367589) := rfl
  have hInt4 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-314443887963 : Int) * (-314443887963 : Int) * (3551639392742155183672921 : Int) = (98874958677287696289369 : Int) * 1884579367589 * 1884579367589 := rfl
  have hBridge8 : (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) = N3.frac (98874958677287696289369) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082E0LogY ^ 2) = (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) := pow_two q11EdgeS003G010082E0LogY
  have hBridge10 : (q11EdgeS003G010082E0LogY ^ 2) = N3.frac (98874958677287696289369) (3551639392742155183672921) := hBridge9.trans hBridge8
  have hInt11 : (12614142376077864835170277251260651105251908672241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44800884968536274359836787613986564957298720563430503661615526010736085961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9776257453435349507774854987964542691382418161 : Int) * (98874958677287696289369 : Int) * (44800884968536274359836787613986564957298720563430503661615526010736085961 : Int) = (966627051726946027265560456509783937347558419759661043234886016830409 : Int) * 12614142376077864835170277251260651105251908672241 * 3551639392742155183672921 := rfl
  have hBridge15 : (q11EdgeS003G010082E0LogP2 * (q11EdgeS003G010082E0LogY ^ 2)) = N3.frac (966627051726946027265560456509783937347558419759661043234886016830409) (44800884968536274359836787613986564957298720563430503661615526010736085961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44800884968536274359836787613986564957298720563430503661615526010736085961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44800884968536274359836787613986564957298720563430503661615526010736085961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (966627051726946027265560456509783937347558419759661043234886016830409 : Int) * 44800884968536274359836787613986564957298720563430503661615526010736085961 = (966627051726946027265560456509783937347558419759661043234886016830409 : Int) * 44800884968536274359836787613986564957298720563430503661615526010736085961 := rfl
  have hBridge19 : (q11EdgeS003G010082E0LogP2 * (q11EdgeS003G010082E0LogY ^ 2)) = q11EdgeS003G010082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082E0LogY ^ 2) 2 q11EdgeS003G010082E0LogP2 q11EdgeS003G010082E0LogP3 q11EdgeS003G010082E0LogP2_exact hBridge19
theorem q11EdgeS003G010082E0LogP4_exact : (q11EdgeS003G010082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G010082E0LogP4 := by
  have hBridge1 : q11EdgeS003G010082E0LogP4 = N3.frac (95575209795850224949277144238084980096342198279998717254832873129839676579342666151862621921) (159116587883963321609849361834147651501394997297697083882042981431563556551602856931760223563962081) := rfl
  have hBridge2 : q11EdgeS003G010082E0LogP3 = N3.frac (966627051726946027265560456509783937347558419759661043234886016830409) (44800884968536274359836787613986564957298720563430503661615526010736085961) := rfl
  have hBridge3 : q11EdgeS003G010082E0LogY = N3.frac (-314443887963) (1884579367589) := rfl
  have hInt4 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-314443887963 : Int) * (-314443887963 : Int) * (3551639392742155183672921 : Int) = (98874958677287696289369 : Int) * 1884579367589 * 1884579367589 := rfl
  have hBridge8 : (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) = N3.frac (98874958677287696289369) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082E0LogY ^ 2) = (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) := pow_two q11EdgeS003G010082E0LogY
  have hBridge10 : (q11EdgeS003G010082E0LogY ^ 2) = N3.frac (98874958677287696289369) (3551639392742155183672921) := hBridge9.trans hBridge8
  have hInt11 : (44800884968536274359836787613986564957298720563430503661615526010736085961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (159116587883963321609849361834147651501394997297697083882042981431563556551602856931760223563962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (966627051726946027265560456509783937347558419759661043234886016830409 : Int) * (98874958677287696289369 : Int) * (159116587883963321609849361834147651501394997297697083882042981431563556551602856931760223563962081 : Int) = (95575209795850224949277144238084980096342198279998717254832873129839676579342666151862621921 : Int) * 44800884968536274359836787613986564957298720563430503661615526010736085961 * 3551639392742155183672921 := rfl
  have hBridge15 : (q11EdgeS003G010082E0LogP3 * (q11EdgeS003G010082E0LogY ^ 2)) = N3.frac (95575209795850224949277144238084980096342198279998717254832873129839676579342666151862621921) (159116587883963321609849361834147651501394997297697083882042981431563556551602856931760223563962081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (159116587883963321609849361834147651501394997297697083882042981431563556551602856931760223563962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (159116587883963321609849361834147651501394997297697083882042981431563556551602856931760223563962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95575209795850224949277144238084980096342198279998717254832873129839676579342666151862621921 : Int) * 159116587883963321609849361834147651501394997297697083882042981431563556551602856931760223563962081 = (95575209795850224949277144238084980096342198279998717254832873129839676579342666151862621921 : Int) * 159116587883963321609849361834147651501394997297697083882042981431563556551602856931760223563962081 := rfl
  have hBridge19 : (q11EdgeS003G010082E0LogP3 * (q11EdgeS003G010082E0LogY ^ 2)) = q11EdgeS003G010082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082E0LogY ^ 2) 3 q11EdgeS003G010082E0LogP3 q11EdgeS003G010082E0LogP4 q11EdgeS003G010082E0LogP3_exact hBridge19
theorem q11EdgeS003G010082E0LogP5_exact : (q11EdgeS003G010082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G010082E0LogP5 := by
  have hBridge1 : q11EdgeS003G010082E0LogP5 = N3.frac (9449994919137793231154861867293612037276300381250423514759415294298376888999246847890171288788783589091519058657849) (565124741567403258619137123826330259892118923718069014769719242033073258281488285815174713176268831794504963830500750508601) := rfl
  have hBridge2 : q11EdgeS003G010082E0LogP4 = N3.frac (95575209795850224949277144238084980096342198279998717254832873129839676579342666151862621921) (159116587883963321609849361834147651501394997297697083882042981431563556551602856931760223563962081) := rfl
  have hBridge3 : q11EdgeS003G010082E0LogY = N3.frac (-314443887963) (1884579367589) := rfl
  have hInt4 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-314443887963 : Int) * (-314443887963 : Int) * (3551639392742155183672921 : Int) = (98874958677287696289369 : Int) * 1884579367589 * 1884579367589 := rfl
  have hBridge8 : (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) = N3.frac (98874958677287696289369) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082E0LogY ^ 2) = (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) := pow_two q11EdgeS003G010082E0LogY
  have hBridge10 : (q11EdgeS003G010082E0LogY ^ 2) = N3.frac (98874958677287696289369) (3551639392742155183672921) := hBridge9.trans hBridge8
  have hInt11 : (159116587883963321609849361834147651501394997297697083882042981431563556551602856931760223563962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (565124741567403258619137123826330259892118923718069014769719242033073258281488285815174713176268831794504963830500750508601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95575209795850224949277144238084980096342198279998717254832873129839676579342666151862621921 : Int) * (98874958677287696289369 : Int) * (565124741567403258619137123826330259892118923718069014769719242033073258281488285815174713176268831794504963830500750508601 : Int) = (9449994919137793231154861867293612037276300381250423514759415294298376888999246847890171288788783589091519058657849 : Int) * 159116587883963321609849361834147651501394997297697083882042981431563556551602856931760223563962081 * 3551639392742155183672921 := rfl
  have hBridge15 : (q11EdgeS003G010082E0LogP4 * (q11EdgeS003G010082E0LogY ^ 2)) = N3.frac (9449994919137793231154861867293612037276300381250423514759415294298376888999246847890171288788783589091519058657849) (565124741567403258619137123826330259892118923718069014769719242033073258281488285815174713176268831794504963830500750508601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (565124741567403258619137123826330259892118923718069014769719242033073258281488285815174713176268831794504963830500750508601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (565124741567403258619137123826330259892118923718069014769719242033073258281488285815174713176268831794504963830500750508601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9449994919137793231154861867293612037276300381250423514759415294298376888999246847890171288788783589091519058657849 : Int) * 565124741567403258619137123826330259892118923718069014769719242033073258281488285815174713176268831794504963830500750508601 = (9449994919137793231154861867293612037276300381250423514759415294298376888999246847890171288788783589091519058657849 : Int) * 565124741567403258619137123826330259892118923718069014769719242033073258281488285815174713176268831794504963830500750508601 := rfl
  have hBridge19 : (q11EdgeS003G010082E0LogP4 * (q11EdgeS003G010082E0LogY ^ 2)) = q11EdgeS003G010082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082E0LogY ^ 2) 4 q11EdgeS003G010082E0LogP4 q11EdgeS003G010082E0LogP5 q11EdgeS003G010082E0LogP4_exact hBridge19
theorem q11EdgeS003G010082E0LogP6_exact : (q11EdgeS003G010082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G010082E0LogP6 := by
  have hBridge1 : q11EdgeS003G010082E0LogP6 = N3.frac (934367857130327990672199122433713366657588110513136434739676273685989835392898058102547740127416482598750048444921551015629180010667107281) (2007119293964019492836959112486736925463119406576748079937375777115382557351855038408171236986692494796525367962876724977935086651724513761981293521) := rfl
  have hBridge2 : q11EdgeS003G010082E0LogP5 = N3.frac (9449994919137793231154861867293612037276300381250423514759415294298376888999246847890171288788783589091519058657849) (565124741567403258619137123826330259892118923718069014769719242033073258281488285815174713176268831794504963830500750508601) := rfl
  have hBridge3 : q11EdgeS003G010082E0LogY = N3.frac (-314443887963) (1884579367589) := rfl
  have hInt4 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-314443887963 : Int) * (-314443887963 : Int) * (3551639392742155183672921 : Int) = (98874958677287696289369 : Int) * 1884579367589 * 1884579367589 := rfl
  have hBridge8 : (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) = N3.frac (98874958677287696289369) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082E0LogY ^ 2) = (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) := pow_two q11EdgeS003G010082E0LogY
  have hBridge10 : (q11EdgeS003G010082E0LogY ^ 2) = N3.frac (98874958677287696289369) (3551639392742155183672921) := hBridge9.trans hBridge8
  have hInt11 : (565124741567403258619137123826330259892118923718069014769719242033073258281488285815174713176268831794504963830500750508601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2007119293964019492836959112486736925463119406576748079937375777115382557351855038408171236986692494796525367962876724977935086651724513761981293521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9449994919137793231154861867293612037276300381250423514759415294298376888999246847890171288788783589091519058657849 : Int) * (98874958677287696289369 : Int) * (2007119293964019492836959112486736925463119406576748079937375777115382557351855038408171236986692494796525367962876724977935086651724513761981293521 : Int) = (934367857130327990672199122433713366657588110513136434739676273685989835392898058102547740127416482598750048444921551015629180010667107281 : Int) * 565124741567403258619137123826330259892118923718069014769719242033073258281488285815174713176268831794504963830500750508601 * 3551639392742155183672921 := rfl
  have hBridge15 : (q11EdgeS003G010082E0LogP5 * (q11EdgeS003G010082E0LogY ^ 2)) = N3.frac (934367857130327990672199122433713366657588110513136434739676273685989835392898058102547740127416482598750048444921551015629180010667107281) (2007119293964019492836959112486736925463119406576748079937375777115382557351855038408171236986692494796525367962876724977935086651724513761981293521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2007119293964019492836959112486736925463119406576748079937375777115382557351855038408171236986692494796525367962876724977935086651724513761981293521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2007119293964019492836959112486736925463119406576748079937375777115382557351855038408171236986692494796525367962876724977935086651724513761981293521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (934367857130327990672199122433713366657588110513136434739676273685989835392898058102547740127416482598750048444921551015629180010667107281 : Int) * 2007119293964019492836959112486736925463119406576748079937375777115382557351855038408171236986692494796525367962876724977935086651724513761981293521 = (934367857130327990672199122433713366657588110513136434739676273685989835392898058102547740127416482598750048444921551015629180010667107281 : Int) * 2007119293964019492836959112486736925463119406576748079937375777115382557351855038408171236986692494796525367962876724977935086651724513761981293521 := rfl
  have hBridge19 : (q11EdgeS003G010082E0LogP5 * (q11EdgeS003G010082E0LogY ^ 2)) = q11EdgeS003G010082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082E0LogY ^ 2) 5 q11EdgeS003G010082E0LogP5 q11EdgeS003G010082E0LogP6 q11EdgeS003G010082E0LogP5_exact hBridge19
def q11EdgeS003G010082E0LogPositive : QI := ⟨((1915998146551 : Rat) / 1099511627776), ((1915998146905 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G010082E0LogPositive_exact : logPos q11EdgeS003G010082E0LogArgument q11EdgeS003G010082E0LogK = q11EdgeS003G010082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G010082E0LogArgument q11EdgeS003G010082E0LogK q11EdgeS003G010082E0LogDown q11EdgeS003G010082E0LogUp q11EdgeS003G010082E0LogY q11EdgeS003G010082E0LogH0 q11EdgeS003G010082E0LogP6 q11EdgeS003G010082E0LogPositive
    q11EdgeS003G010082E0LogDown_exact q11EdgeS003G010082E0LogUp_exact q11EdgeS003G010082E0LogY_exact q11EdgeS003G010082E0LogH0_exact q11EdgeS003G010082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082E0LogDown = N3.frac (785067739813) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082E0LogUp = N3.frac (392533869907) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G010082E0LogY = N3.frac (-314443887963) (1884579367589) := rfl
  have hBridge7 : q11EdgeS003G010082E0LogH0 = N3.frac (219626458733363620279566047283766835226783354318212256163479767746042956951075306581178623082205482142512598158841550556783532) (217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385) := rfl
  have hBridge8 : q11EdgeS003G010082E0LogP6 = N3.frac (934367857130327990672199122433713366657588110513136434739676273685989835392898058102547740127416482598750048444921551015629180010667107281) (2007119293964019492836959112486736925463119406576748079937375777115382557351855038408171236986692494796525367962876724977935086651724513761981293521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (785067739813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785067739812 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G010082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1884579367589 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1884579367588 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-314443887963 : Int) * 1 < (0 : Int) * 1884579367589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314443887962 rfl
  have hBridge16 : q11EdgeS003G010082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G010082E0LogY) = N3.frac (314443887963) (1884579367589) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-314443887963) (1884579367589))
  have hInt18 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (410033634807717649091975632879896678045845244660924467008984909002842846669980417491500351514451714494786892585287473002335319933776200765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-314443887963 : Int) * (219626458733363620279566047283766835226783354318212256163479767746042956951075306581178623082205482142512598158841550556783532 : Int) * (410033634807717649091975632879896678045845244660924467008984909002842846669980417491500351514451714494786892585287473002335319933776200765 : Int) = (-69060197583664233105327940910355539204665746762109266927522688301353992592109155774988007520951626365764628614774812601146441205851425316 : Int) * 1884579367589 * 217573025503450254568367792673137150058465785631456570686341908182733204438372990038842264572863500240884411074742788945811385 := rfl
  have hBridge22 : (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogH0) = N3.frac (-69060197583664233105327940910355539204665746762109266927522688301353992592109155774988007520951626365764628614774812601146441205851425316) (410033634807717649091975632879896678045845244660924467008984909002842846669980417491500351514451714494786892585287473002335319933776200765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (410033634807717649091975632879896678045845244660924467008984909002842846669980417491500351514451714494786892585287473002335319933776200765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (410033634807717649091975632879896678045845244660924467008984909002842846669980417491500351514451714494786892585287473002335319933776200765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-69060197583664233105327940910355539204665746762109266927522688301353992592109155774988007520951626365764628614774812601146441205851425316 : Int) * (410033634807717649091975632879896678045845244660924467008984909002842846669980417491500351514451714494786892585287473002335319933776200765 : Int) = (-138120395167328466210655881820711078409331493524218533855045376602707985184218311549976015041903252731529257229549625202292882411702850632 : Int) * 1 * 410033634807717649091975632879896678045845244660924467008984909002842846669980417491500351514451714494786892585287473002335319933776200765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogH0)) = N3.frac (-138120395167328466210655881820711078409331493524218533855045376602707985184218311549976015041903252731529257229549625202292882411702850632) (410033634807717649091975632879896678045845244660924467008984909002842846669980417491500351514451714494786892585287473002335319933776200765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2007119293964019492836959112486736925463119406576748079937375777115382557351855038408171236986692494796525367962876724977935086651724513761981293521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3782575609694392040731144919696105388139499802189600863880549660760355078617960490839274655050400787852448451190073739588084385581200899641803233415454363090869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (314443887963 : Int) * (934367857130327990672199122433713366657588110513136434739676273685989835392898058102547740127416482598750048444921551015629180010667107281 : Int) * (3782575609694392040731144919696105388139499802189600863880549660760355078617960490839274655050400787852448451190073739588084385581200899641803233415454363090869 : Int) = (293806261783717245388371889913373485759334175605993535525016027273806712843041249067877785961484187798920899317055734563882690741227767026756065558603 : Int) * 1884579367589 * 2007119293964019492836959112486736925463119406576748079937375777115382557351855038408171236986692494796525367962876724977935086651724513761981293521 := rfl
  have hBridge32 : ((-q11EdgeS003G010082E0LogY) * q11EdgeS003G010082E0LogP6) = N3.frac (293806261783717245388371889913373485759334175605993535525016027273806712843041249067877785961484187798920899317055734563882690741227767026756065558603) (3782575609694392040731144919696105388139499802189600863880549660760355078617960490839274655050400787852448451190073739588084385581200899641803233415454363090869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1884579367589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-314443887963 : Int) * (-314443887963 : Int) * (3551639392742155183672921 : Int) = (98874958677287696289369 : Int) * 1884579367589 * 1884579367589 := rfl
  have hBridge37 : (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) = N3.frac (98874958677287696289369) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G010082E0LogY ^ 2) = (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogY) := pow_two q11EdgeS003G010082E0LogY
  have hBridge39 : (q11EdgeS003G010082E0LogY ^ 2) = N3.frac (98874958677287696289369) (3551639392742155183672921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3551639392742155183672921 - (98874958677287696289369 : Int) * 1) * (3551639392742155183672921 : Int) = (3452764434064867487383552 : Int) * 1 * 3551639392742155183672921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G010082E0LogY ^ 2)) = N3.frac (3452764434064867487383552) (3551639392742155183672921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3782575609694392040731144919696105388139499802189600863880549660760355078617960490839274655050400787852448451190073739588084385581200899641803233415454363090869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3551639392742155183672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3677271561128389036705421955330551310301615559740520965503698246232769726004135044489325294949209656025926054166358916282206819170046024668759421312396771196928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3452764434064867487383552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (293806261783717245388371889913373485759334175605993535525016027273806712843041249067877785961484187798920899317055734563882690741227767026756065558603 : Int) * 3551639392742155183672921 * (3677271561128389036705421955330551310301615559740520965503698246232769726004135044489325294949209656025926054166358916282206819170046024668759421312396771196928 : Int) = (293806261783717245388371889913373485759334175605993535525016027273806712843041249067877785961484187798920899317055734563882690741227767026756065558603 : Int) * 3782575609694392040731144919696105388139499802189600863880549660760355078617960490839274655050400787852448451190073739588084385581200899641803233415454363090869 * (3452764434064867487383552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G010082E0LogY) * q11EdgeS003G010082E0LogP6) / ((1 : Rat) - (q11EdgeS003G010082E0LogY ^ 2))) = N3.frac (293806261783717245388371889913373485759334175605993535525016027273806712843041249067877785961484187798920899317055734563882690741227767026756065558603) (3677271561128389036705421955330551310301615559740520965503698246232769726004135044489325294949209656025926054166358916282206819170046024668759421312396771196928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3677271561128389036705421955330551310301615559740520965503698246232769726004135044489325294949209656025926054166358916282206819170046024668759421312396771196928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1838635780564194518352710977665275655150807779870260482751849123116384863002067522244662647474604828012963027083179458141103409585023012334379710656198385598464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (293806261783717245388371889913373485759334175605993535525016027273806712843041249067877785961484187798920899317055734563882690741227767026756065558603 : Int) * (1838635780564194518352710977665275655150807779870260482751849123116384863002067522244662647474604828012963027083179458141103409585023012334379710656198385598464 : Int) = (293806261783717245388371889913373485759334175605993535525016027273806712843041249067877785961484187798920899317055734563882690741227767026756065558603 : Int) * 1 * 3677271561128389036705421955330551310301615559740520965503698246232769726004135044489325294949209656025926054166358916282206819170046024668759421312396771196928 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G010082E0LogY) * q11EdgeS003G010082E0LogP6) / ((1 : Rat) - (q11EdgeS003G010082E0LogY ^ 2)))) = N3.frac (293806261783717245388371889913373485759334175605993535525016027273806712843041249067877785961484187798920899317055734563882690741227767026756065558603) (1838635780564194518352710977665275655150807779870260482751849123116384863002067522244662647474604828012963027083179458141103409585023012334379710656198385598464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G010082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G010082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G010082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G010082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((392533869907 : Int) * 1099511627776 - (785067739813 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G010082E0LogUp - q11EdgeS003G010082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (785067739813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (785067739813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (785067739813 : Int) = (1 : Int) * 1099511627776 * (785067739813 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G010082E0LogUp - q11EdgeS003G010082E0LogDown) / q11EdgeS003G010082E0LogDown) = N3.frac (1) (785067739813) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (410033634807717649091975632879896678045845244660924467008984909002842846669980417491500351514451714494786892585287473002335319933776200765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1838635780564194518352710977665275655150807779870260482751849123116384863002067522244662647474604828012963027083179458141103409585023012334379710656198385598464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14446423990147242644199871967370023004756346841837760935907385967343023923587673389065206515871895077244709498510695742537241075310895096912983440870130172559360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-138120395167328466210655881820711078409331493524218533855045376602707985184218311549976015041903252731529257229549625202292882411702850632 : Int) * 1838635780564194518352710977665275655150807779870260482751849123116384863002067522244662647474604828012963027083179458141103409585023012334379710656198385598464 - (293806261783717245388371889913373485759334175605993535525016027273806712843041249067877785961484187798920899317055734563882690741227767026756065558603 : Int) * 410033634807717649091975632879896678045845244660924467008984909002842846669980417491500351514451714494786892585287473002335319933776200765) * (14446423990147242644199871967370023004756346841837760935907385967343023923587673389065206515871895077244709498510695742537241075310895096912983440870130172559360 : Int) = (-4866297839581301545839934239044628152064598526375316871794585235494188808990364507968221297295977415595298557356813032507967461777900445662784753516426775813563 : Int) * 410033634807717649091975632879896678045845244660924467008984909002842846669980417491500351514451714494786892585287473002335319933776200765 * 1838635780564194518352710977665275655150807779870260482751849123116384863002067522244662647474604828012963027083179458141103409585023012334379710656198385598464 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082E0LogY) * q11EdgeS003G010082E0LogP6) / ((1 : Rat) - (q11EdgeS003G010082E0LogY ^ 2))))) = N3.frac (-4866297839581301545839934239044628152064598526375316871794585235494188808990364507968221297295977415595298557356813032507967461777900445662784753516426775813563) (14446423990147242644199871967370023004756346841837760935907385967343023923587673389065206515871895077244709498510695742537241075310895096912983440870130172559360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G010082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14446423990147242644199871967370023004756346841837760935907385967343023923587673389065206515871895077244709498510695742537241075310895096912983440870130172559360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1377718352331852211399066158997537899470934566673065274801958653196623222693221415430565501773061282848807287074155401471828563242997655574129432761204736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4866297839581301545839934239044628152064598526375316871794585235494188808990364507968221297295977415595298557356813032507967461777900445662784753516426775813563 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 14446423990147242644199871967370023004756346841837760935907385967343023923587673389065206515871895077244709498510695742537241075310895096912983440870130172559360) * (1377718352331852211399066158997537899470934566673065274801958653196623222693221415430565501773061282848807287074155401471828563242997655574129432761204736000000000000000000000 : Int) = (2400798448014359243237040349767088497377752576119998478323245826942957762751601174737525016993376997690728907658075309442011634057495432007011570195919207876358546197400599861 : Int) * 14446423990147242644199871967370023004756346841837760935907385967343023923587673389065206515871895077244709498510695742537241075310895096912983440870130172559360 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082E0LogY) * q11EdgeS003G010082E0LogP6) / ((1 : Rat) - (q11EdgeS003G010082E0LogY ^ 2))))) + ((q11EdgeS003G010082E0LogK : Rat) * L2.lo)) = N3.frac (2400798448014359243237040349767088497377752576119998478323245826942957762751601174737525016993376997690728907658075309442011634057495432007011570195919207876358546197400599861) (1377718352331852211399066158997537899470934566673065274801958653196623222693221415430565501773061282848807287074155401471828563242997655574129432761204736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (410033634807717649091975632879896678045845244660924467008984909002842846669980417491500351514451714494786892585287473002335319933776200765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1838635780564194518352710977665275655150807779870260482751849123116384863002067522244662647474604828012963027083179458141103409585023012334379710656198385598464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (101124967931030698509399103771590161033294427892864326551351701771401167465113713723456445611103265540712966489574870197760687527176265678390884086090911207915520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-138120395167328466210655881820711078409331493524218533855045376602707985184218311549976015041903252731529257229549625202292882411702850632 : Int) * 1838635780564194518352710977665275655150807779870260482751849123116384863002067522244662647474604828012963027083179458141103409585023012334379710656198385598464 + (293806261783717245388371889913373485759334175605993535525016027273806712843041249067877785961484187798920899317055734563882690741227767026756065558603 : Int) * 410033634807717649091975632879896678045845244660924467008984909002842846669980417491500351514451714494786892585287473002335319933776200765) * (101124967931030698509399103771590161033294427892864326551351701771401167465113713723456445611103265540712966489574870197760687527176265678390884086090911207915520 : Int) = (-34064084844750422024670642680591489173981106251100458785902807740707558662813813143043011683605285453403829243616392302679641430418207138104438901671820219248611 : Int) * 410033634807717649091975632879896678045845244660924467008984909002842846669980417491500351514451714494786892585287473002335319933776200765 * 1838635780564194518352710977665275655150807779870260482751849123116384863002067522244662647474604828012963027083179458141103409585023012334379710656198385598464 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082E0LogY) * q11EdgeS003G010082E0LogP6) / ((1 : Rat) - (q11EdgeS003G010082E0LogY ^ 2))))) = N3.frac (-34064084844750422024670642680591489173981106251100458785902807740707558662813813143043011683605285453403829243616392302679641430418207138104438901671820219248611) (101124967931030698509399103771590161033294427892864326551351701771401167465113713723456445611103265540712966489574870197760687527176265678390884086090911207915520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (101124967931030698509399103771590161033294427892864326551351701771401167465113713723456445611103265540712966489574870197760687527176265678390884086090911207915520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (785067739813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (101124967931030698509399103771590161033294427892864326551351701771401167465113713723456445611103265540712966489574870197760687527176265678390884086090911207915520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34064084844750422024670642680591489173981106251100458785902807740707558662813813143043011683605285453403829243616392302679641430418207138104438901671820219248611 : Int) * 785067739813 + (1 : Int) * 101124967931030698509399103771590161033294427892864326551351701771401167465113713723456445611103265540712966489574870197760687527176265678390884086090911207915520) * (101124967931030698509399103771590161033294427892864326551351701771401167465113713723456445611103265540712966489574870197760687527176265678390884086090911207915520 : Int) = (-34064084844621611524884830233414197146424676827333349555128258588164120317866631721513403755059535849364363246075730259898876203461150177684506327093073325977571 : Int) * 101124967931030698509399103771590161033294427892864326551351701771401167465113713723456445611103265540712966489574870197760687527176265678390884086090911207915520 * 785067739813 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082E0LogY) * q11EdgeS003G010082E0LogP6) / ((1 : Rat) - (q11EdgeS003G010082E0LogY ^ 2))))) + ((q11EdgeS003G010082E0LogUp - q11EdgeS003G010082E0LogDown) / q11EdgeS003G010082E0LogDown)) = N3.frac (-34064084844621611524884830233414197146424676827333349555128258588164120317866631721513403755059535849364363246075730259898876203461150177684506327093073325977571) (101124967931030698509399103771590161033294427892864326551351701771401167465113713723456445611103265540712966489574870197760687527176265678390884086090911207915520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G010082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (101124967931030698509399103771590161033294427892864326551351701771401167465113713723456445611103265540712966489574870197760687527176265678390884086090911207915520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9644028466322965479793463112982765296296541966711456923613710572376362558852549908013958512411428979941651009519087810302799942700983589018906029328433152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34064084844621611524884830233414197146424676827333349555128258588164120317866631721513403755059535849364363246075730259898876203461150177684506327093073325977571 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 101124967931030698509399103771590161033294427892864326551351701771401167465113713723456445611103265540712966489574870197760687527176265678390884086090911207915520) * (9644028466322965479793463112982765296296541966711456923613710572376362558852549908013958512411428979941651009519087810302799942700983589018906029328433152000000000000000000000 : Int) = (16805589139194949373708217799139739340725127233184898923775961730981017671315344016808376415608115836344896206627697855131312400054544511833301592463147683527353322780824654733 : Int) * 101124967931030698509399103771590161033294427892864326551351701771401167465113713723456445611103265540712966489574870197760687527176265678390884086090911207915520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082E0LogY) * q11EdgeS003G010082E0LogP6) / ((1 : Rat) - (q11EdgeS003G010082E0LogY ^ 2))))) + ((q11EdgeS003G010082E0LogUp - q11EdgeS003G010082E0LogDown) / q11EdgeS003G010082E0LogDown)) + ((q11EdgeS003G010082E0LogK : Rat) * L2.hi)) = N3.frac (16805589139194949373708217799139739340725127233184898923775961730981017671315344016808376415608115836344896206627697855131312400054544511833301592463147683527353322780824654733) (9644028466322965479793463112982765296296541966711456923613710572376362558852549908013958512411428979941651009519087810302799942700983589018906029328433152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1377718352331852211399066158997537899470934566673065274801958653196623222693221415430565501773061282848807287074155401471828563242997655574129432761204736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1915998146551 : Int) * 1377718352331852211399066158997537899470934566673065274801958653196623222693221415430565501773061282848807287074155401471828563242997655574129432761204736000000000000000000000 ≤ (2400798448014359243237040349767088497377752576119998478323245826942957762751601174737525016993376997690728907658075309442011634057495432007011570195919207876358546197400599861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1236220631728359137494568665370249296885472313442807172584401570931473949585647952923281982516007088004446602012289428081648110443355235535563130876239740912828573126949339136 rfl
  have hInt115 : (2400798448014359243237040349767088497377752576119998478323245826942957762751601174737525016993376997690728907658075309442011634057495432007011570195919207876358546197400599861 : Int) * 1099511627776 < ((1915998146551 : Int)+1) * 1377718352331852211399066158997537899470934566673065274801958653196623222693221415430565501773061282848807287074155401471828563242997655574129432761204736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141497720603493073904497493627288602585462253230258102217557082265149273107573462507283519257054194844360685061865973390180452799642420038566301884964995087171426873050660863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082E0LogY) * q11EdgeS003G010082E0LogP6) / ((1 : Rat) - (q11EdgeS003G010082E0LogY ^ 2))))) + ((q11EdgeS003G010082E0LogK : Rat) * L2.lo))) = N3.frac (1915998146551) 1099511627776 := root129_rdn_cert (1915998146551 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9644028466322965479793463112982765296296541966711456923613710572376362558852549908013958512411428979941651009519087810302799942700983589018906029328433152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1915998146905 : Int)-1) * 9644028466322965479793463112982765296296541966711456923613710572376362558852549908013958512411428979941651009519087810302799942700983589018906029328433152000000000000000000000 < (16805589139194949373708217799139739340725127233184898923775961730981017671315344016808376415608115836344896206627697855131312400054544511833301592463147683527353322780824654733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6678398021597708472413523215294830061416219953048095370317514731421578596480088251173326137134130014134599546313361873423610253741652278897887978004191943826859005114012663807 rfl
  have hInt119 : (16805589139194949373708217799139739340725127233184898923775961730981017671315344016808376415608115836344896206627697855131312400054544511833301592463147683527353322780824654733 : Int) * 1099511627776 ≤ (1915998146905 : Int) * 9644028466322965479793463112982765296296541966711456923613710572376362558852549908013958512411428979941651009519087810302799942700983589018906029328433152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2965630444725257007379939897687935234880322013663361553296195840954783962372461656840632375277298965807051463205725936879189688959331310121018051324241208173140994885987336192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082E0LogY) * q11EdgeS003G010082E0LogP6) / ((1 : Rat) - (q11EdgeS003G010082E0LogY ^ 2))))) + ((q11EdgeS003G010082E0LogUp - q11EdgeS003G010082E0LogDown) / q11EdgeS003G010082E0LogDown)) + ((q11EdgeS003G010082E0LogK : Rat) * L2.hi))) = N3.frac (1915998146905) 1099511627776 := root129_rup_cert (1915998146905 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G010082E0LogPositive.lo = N3.frac (1915998146551) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G010082E0LogPositive.hi = N3.frac (1915998146905) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1915998146551 : Int) * 1099511627776 = (1915998146551 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082E0LogY) * q11EdgeS003G010082E0LogP6) / ((1 : Rat) - (q11EdgeS003G010082E0LogY ^ 2))))) + ((q11EdgeS003G010082E0LogK : Rat) * L2.lo))) = q11EdgeS003G010082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1915998146905 : Int) * 1099511627776 = (1915998146905 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G010082E0LogY * q11EdgeS003G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082E0LogY) * q11EdgeS003G010082E0LogP6) / ((1 : Rat) - (q11EdgeS003G010082E0LogY ^ 2))))) + ((q11EdgeS003G010082E0LogUp - q11EdgeS003G010082E0LogDown) / q11EdgeS003G010082E0LogDown)) + ((q11EdgeS003G010082E0LogK : Rat) * L2.hi))) = q11EdgeS003G010082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G010082E0LogValue : QI := ⟨((1915998146551 : Rat) / 1099511627776), ((1915998146905 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G010082E0LogValue_exact : logI q11EdgeS003G010082E0LogArgument = q11EdgeS003G010082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G010082E0LogArgument q11EdgeS003G010082E0LogK q11EdgeS003G010082E0LogPositive q11EdgeS003G010082E0LogValue q11EdgeS003G010082E0LogK_exact q11EdgeS003G010082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082E0LogArgument = N3.frac (570487908385008791548307133099406386533681) (99873242932482800886878219161242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99873242932482800886878219161242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99873242932482800886878219161242024999999 rfl
  have hInt7 : (0 : Int) * 99873242932482800886878219161242025000000 < (570487908385008791548307133099406386533681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 570487908385008791548307133099406386533680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G010082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082E0LogPositive.lo = N3.frac (1915998146551) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G010082E0LogPositive.hi = N3.frac (1915998146905) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G010082E0LogValue.lo = N3.frac (1915998146551) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G010082E0LogValue.hi = N3.frac (1915998146905) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1915998146551 : Int) * 1099511627776 = (1915998146551 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G010082E0LogPositive.lo = q11EdgeS003G010082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1915998146905 : Int) * 1099511627776 = (1915998146905 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G010082E0LogPositive.hi = q11EdgeS003G010082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G010082E0AtanMagnitude : Rat := ((751470202252113305209 : Rat) / 76029228012500000000)
def q11EdgeS003G010082E0AtanReduced : Rat := ((76029228012500000000 : Rat) / 751470202252113305209)
def q11EdgeS003G010082E0AtanRatio : Rat := ((76029228012500000000 : Rat) / 751470202252113305209)
def q11EdgeS003G010082E0AtanDown : Rat := ((111241962755 : Rat) / 1099511627776)
def q11EdgeS003G010082E0AtanUp : Rat := ((27810490689 : Rat) / 274877906944)
def q11EdgeS003G010082E0AtanIndex : Nat := 0
theorem q11EdgeS003G010082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G010082E0AtanArgument = q11EdgeS003G010082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G010082E0AtanArgument = N3.frac (751470202252113305209) (76029228012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (0 : Int) * 76029228012500000000 ≤ (751470202252113305209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751470202252113305209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G010082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G010082E0AtanMagnitude = N3.frac (751470202252113305209) (76029228012500000000) := rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751470202252113305209 : Int) * 76029228012500000000 = (751470202252113305209 : Int) * 76029228012500000000 := rfl
  have hBridge11 : q11EdgeS003G010082E0AtanArgument = q11EdgeS003G010082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G010082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G010082E0AtanMagnitude = q11EdgeS003G010082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G010082E0AtanMagnitude = N3.frac (751470202252113305209) (76029228012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (1 : Int) * 76029228012500000000 < (751470202252113305209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 675440974239613305208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G010082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (751470202252113305209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751470202252113305209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 76029228012500000000 * (751470202252113305209 : Int) = (76029228012500000000 : Int) * 1 * (751470202252113305209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G010082E0AtanMagnitude) = N3.frac (76029228012500000000) (751470202252113305209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G010082E0AtanReduced = N3.frac (76029228012500000000) (751470202252113305209) := rfl
  have hInt14 : (751470202252113305209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (751470202252113305209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (76029228012500000000 : Int) * 751470202252113305209 = (76029228012500000000 : Int) * 751470202252113305209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G010082E0AtanMagnitude) = q11EdgeS003G010082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G010082E0AtanIndex_exact : atIdx q11EdgeS003G010082E0AtanReduced = q11EdgeS003G010082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G010082E0AtanReduced = N3.frac (76029228012500000000) (751470202252113305209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (751470202252113305209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751470202252113305208 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (76029228012500000000 : Int) * 8 < (1 : Int) * 751470202252113305209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143236378152113305208 rfl
  have hBridge13 : q11EdgeS003G010082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G010082E0AtanIndex]
theorem q11EdgeS003G010082E0AtanRatio_exact : (q11EdgeS003G010082E0AtanReduced - (q11EdgeS003G010082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G010082E0AtanReduced * ((q11EdgeS003G010082E0AtanIndex : Rat) / 4)) = q11EdgeS003G010082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G010082E0AtanReduced = N3.frac (76029228012500000000) (751470202252113305209) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G010082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G010082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G010082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G010082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (751470202252113305209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751470202252113305209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((76029228012500000000 : Int) * 1 - (0 : Int) * 751470202252113305209) * (751470202252113305209 : Int) = (76029228012500000000 : Int) * 751470202252113305209 * 1 := rfl
  have hBridge16 : (q11EdgeS003G010082E0AtanReduced - ((q11EdgeS003G010082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (76029228012500000000) (751470202252113305209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (751470202252113305209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76029228012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 751470202252113305209 * 1 := rfl
  have hBridge22 : (q11EdgeS003G010082E0AtanReduced * ((q11EdgeS003G010082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G010082E0AtanReduced * ((q11EdgeS003G010082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (751470202252113305209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751470202252113305209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (76029228012500000000 : Int) * 1 * (751470202252113305209 : Int) = (76029228012500000000 : Int) * 751470202252113305209 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082E0AtanReduced - ((q11EdgeS003G010082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082E0AtanReduced * ((q11EdgeS003G010082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (76029228012500000000) (751470202252113305209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G010082E0AtanRatio = N3.frac (76029228012500000000) (751470202252113305209) := rfl
  have hInt35 : (751470202252113305209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (751470202252113305209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (76029228012500000000 : Int) * 751470202252113305209 = (76029228012500000000 : Int) * 751470202252113305209 := rfl
  have hBridge38 : ((q11EdgeS003G010082E0AtanReduced - ((q11EdgeS003G010082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082E0AtanReduced * ((q11EdgeS003G010082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G010082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G010082E0AtanDown_exact : rdn q11EdgeS003G010082E0AtanRatio = q11EdgeS003G010082E0AtanDown := by
  have hBridge1 : q11EdgeS003G010082E0AtanRatio = N3.frac (76029228012500000000) (751470202252113305209) := rfl
  have hInt2 : 0 < (751470202252113305209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (111241962755 : Int) * 751470202252113305209 ≤ (76029228012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154626857100474509205 rfl
  have hInt4 : (76029228012500000000 : Int) * 1099511627776 < ((111241962755 : Int)+1) * 751470202252113305209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596843345151638796003 rfl
  have hBridge5 : (rdn q11EdgeS003G010082E0AtanRatio) = N3.frac (111241962755) 1099511627776 := root129_rdn_cert (111241962755 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082E0AtanDown = N3.frac (111241962755) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111241962755 : Int) * 1099511627776 = (111241962755 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G010082E0AtanRatio) = q11EdgeS003G010082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G010082E0AtanUp_exact : rup q11EdgeS003G010082E0AtanRatio = q11EdgeS003G010082E0AtanUp := by
  have hBridge1 : q11EdgeS003G010082E0AtanRatio = N3.frac (76029228012500000000) (751470202252113305209) := rfl
  have hInt2 : 0 < (751470202252113305209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((111241962756 : Int)-1) * 751470202252113305209 < (76029228012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154626857100474509204 rfl
  have hInt4 : (76029228012500000000 : Int) * 1099511627776 ≤ (111241962756 : Int) * 751470202252113305209 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596843345151638796004 rfl
  have hBridge5 : (rup q11EdgeS003G010082E0AtanRatio) = N3.frac (111241962756) 1099511627776 := root129_rup_cert (111241962756 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082E0AtanUp = N3.frac (27810490689) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111241962756 : Int) * 274877906944 = (27810490689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G010082E0AtanRatio) = q11EdgeS003G010082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G010082E0AtanH0 : Rat := ((23161435316888010414237201061339902612834931915968900025064797118258109025607059414954605483361441831503614905399399303309 : Rat) / (9 * 2 ^ 400))
def q11EdgeS003G010082E0AtanH1 : Rat := ((6368890787521418281870207298269338509127383947915972333478795127808875194798413184363307126294683 : Rat) / (9 * 2 ^ 320))
def q11EdgeS003G010082E0AtanH2 : Rat := ((15786275921041424173360341864290006993896401629543980234712448661313354609 : Rat) / (45 * 2 ^ 240))
def q11EdgeS003G010082E0AtanH3 : Rat := ((13049670493154739012555155670523014275125740184109 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G010082E0AtanH4 : Rat := ((1198801004296605241550701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G010082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082E0AtanP1 : Rat := ((12374774277584807190025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G010082E0AtanP2 : Rat := ((153135038421174586673594041423354936459500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G010082E0AtanP3 : Rat := ((1895011534451312438807956061438730477972373438314516107720981265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G010082E0AtanP4 : Rat := ((23450339992254616847178266719550844075252092170618869035568419896179061588810824375390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G010082E0AtanP5 : Rat := ((290192664136770739230953757777274305266577946337172571377985804270705911353328719741742368261229092167978515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G010082E0AtanP6 : Rat := ((3591068715703517710161174812205998864572336674415311012543322307431351876786905667827152455442418084244700828788429829132226806640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G010082E0AtanH6_exact : hsum (-q11EdgeS003G010082E0AtanDown ^ 2) 6 0 = q11EdgeS003G010082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G010082E0AtanDown = N3.frac (111241962755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111241962755 : Int) * (111241962755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374774277584807190025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082E0AtanDown ^ 2) = (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) := pow_two q11EdgeS003G010082E0AtanDown
  have hBridge8 : (q11EdgeS003G010082E0AtanDown ^ 2) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082E0AtanDown ^ 2)) = N3.frac (-12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G010082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G010082E0AtanH5_exact : hsum (-q11EdgeS003G010082E0AtanDown ^ 2) 5 1 = q11EdgeS003G010082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G010082E0AtanDown = N3.frac (111241962755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111241962755 : Int) * (111241962755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374774277584807190025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082E0AtanDown ^ 2) = (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) := pow_two q11EdgeS003G010082E0AtanDown
  have hBridge8 : (q11EdgeS003G010082E0AtanDown ^ 2) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082E0AtanDown ^ 2)) = N3.frac (-12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12374774277584807190025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH6)) = q11EdgeS003G010082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082E0AtanDown ^ 2) 5 0 q11EdgeS003G010082E0AtanH6 q11EdgeS003G010082E0AtanH5 q11EdgeS003G010082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9e311d99cdfb7d75 : q11EdgeS003G010082E0AtanH4 = N3.frac (1198801004296605241550701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082E0AtanH4_exact : hsum (-q11EdgeS003G010082E0AtanDown ^ 2) 4 2 = q11EdgeS003G010082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G010082E0AtanDown = N3.frac (111241962755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111241962755 : Int) * (111241962755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374774277584807190025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082E0AtanDown ^ 2) = (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) := pow_two q11EdgeS003G010082E0AtanDown
  have hBridge8 : (q11EdgeS003G010082E0AtanDown ^ 2) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082E0AtanDown ^ 2)) = N3.frac (-12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082E0AtanH4 = N3.frac (1198801004296605241550701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e311d99cdfb7d75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-12374774277584807190025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1124979479780437017275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH5) = N3.frac (-1124979479780437017275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1124979479780437017275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1198801004296605241550701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH5)) = N3.frac (1198801004296605241550701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1198801004296605241550701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1198801004296605241550701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH5)) = q11EdgeS003G010082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082E0AtanDown ^ 2) 4 1 q11EdgeS003G010082E0AtanH5 q11EdgeS003G010082E0AtanH4 q11EdgeS003G010082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2ff936f95dd66dd1 : q11EdgeS003G010082E0AtanH3 = N3.frac (13049670493154739012555155670523014275125740184109) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082E0AtanH3_exact : hsum (-q11EdgeS003G010082E0AtanDown ^ 2) 3 3 = q11EdgeS003G010082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G010082E0AtanDown = N3.frac (111241962755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111241962755 : Int) * (111241962755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374774277584807190025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082E0AtanDown ^ 2) = (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) := pow_two q11EdgeS003G010082E0AtanDown
  have hBridge8 : (q11EdgeS003G010082E0AtanDown ^ 2) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082E0AtanDown ^ 2)) = N3.frac (-12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082E0AtanH3 = N3.frac (13049670493154739012555155670523014275125740184109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2ff936f95dd66dd1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082E0AtanH4 = N3.frac (1198801004296605241550701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e311d99cdfb7d75
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-12374774277584807190025 : Int) * (1198801004296605241550701 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-14834891831912464468286831989076128825378957525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH4) = N3.frac (-14834891831912464468286831989076128825378957525) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-14834891831912464468286831989076128825378957525 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13049670493154739012555155670523014275125740184109 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH4)) = N3.frac (13049670493154739012555155670523014275125740184109) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13049670493154739012555155670523014275125740184109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13049670493154739012555155670523014275125740184109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH4)) = q11EdgeS003G010082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082E0AtanDown ^ 2) 3 2 q11EdgeS003G010082E0AtanH4 q11EdgeS003G010082E0AtanH3 q11EdgeS003G010082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d23b44ae86822b3c : q11EdgeS003G010082E0AtanH2 = N3.frac (15786275921041424173360341864290006993896401629543980234712448661313354609) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082E0AtanH2_exact : hsum (-q11EdgeS003G010082E0AtanDown ^ 2) 2 4 = q11EdgeS003G010082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G010082E0AtanDown = N3.frac (111241962755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111241962755 : Int) * (111241962755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374774277584807190025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082E0AtanDown ^ 2) = (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) := pow_two q11EdgeS003G010082E0AtanDown
  have hBridge8 : (q11EdgeS003G010082E0AtanDown ^ 2) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082E0AtanDown ^ 2)) = N3.frac (-12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082E0AtanH2 = N3.frac (15786275921041424173360341864290006993896401629543980234712448661313354609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d23b44ae86822b3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082E0AtanH3 = N3.frac (13049670493154739012555155670523014275125740184109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2ff936f95dd66dd1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-12374774277584807190025 : Int) * (13049670493154739012555155670523014275125740184109 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-23069532392806958577867128479251929710190688467318077676401430064044675 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH3) = N3.frac (-23069532392806958577867128479251929710190688467318077676401430064044675) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-23069532392806958577867128479251929710190688467318077676401430064044675 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15786275921041424173360341864290006993896401629543980234712448661313354609 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH3)) = N3.frac (15786275921041424173360341864290006993896401629543980234712448661313354609) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15786275921041424173360341864290006993896401629543980234712448661313354609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15786275921041424173360341864290006993896401629543980234712448661313354609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH3)) = q11EdgeS003G010082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082E0AtanDown ^ 2) 2 3 q11EdgeS003G010082E0AtanH3 q11EdgeS003G010082E0AtanH2 q11EdgeS003G010082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c70f2e1c0a36a10f : q11EdgeS003G010082E0AtanH1 = N3.frac (6368890787521418281870207298269338509127383947915972333478795127808875194798413184363307126294683) (((9 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082E0AtanH1_exact : hsum (-q11EdgeS003G010082E0AtanDown ^ 2) 1 5 = q11EdgeS003G010082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G010082E0AtanDown = N3.frac (111241962755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111241962755 : Int) * (111241962755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374774277584807190025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082E0AtanDown ^ 2) = (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) := pow_two q11EdgeS003G010082E0AtanDown
  have hBridge8 : (q11EdgeS003G010082E0AtanDown ^ 2) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082E0AtanDown ^ 2)) = N3.frac (-12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082E0AtanH1 = N3.frac (6368890787521418281870207298269338509127383947915972333478795127808875194798413184363307126294683) (((9 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c70f2e1c0a36a10f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082E0AtanH2 = N3.frac (15786275921041424173360341864290006993896401629543980234712448661313354609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d23b44ae86822b3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-12374774277584807190025 : Int) * (15786275921041424173360341864290006993896401629543980234712448661313354609 : Int) * (((9 * 2 ^ 320 : Nat) : Int) : Int) = (-39070320241311965314857820239317834680729619153985976362329695657783982543508465705579134515045 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH2) = N3.frac (-39070320241311965314857820239317834680729619153985976362329695657783982543508465705579134515045) (((9 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 320 : Nat) : Int) + (-39070320241311965314857820239317834680729619153985976362329695657783982543508465705579134515045 : Int) * 3) * (((9 * 2 ^ 320 : Nat) : Int) : Int) = (6368890787521418281870207298269338509127383947915972333478795127808875194798413184363307126294683 : Int) * 3 * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH2)) = N3.frac (6368890787521418281870207298269338509127383947915972333478795127808875194798413184363307126294683) (((9 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (6368890787521418281870207298269338509127383947915972333478795127808875194798413184363307126294683 : Int) * ((9 * 2 ^ 320 : Nat) : Int) = (6368890787521418281870207298269338509127383947915972333478795127808875194798413184363307126294683 : Int) * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH2)) = q11EdgeS003G010082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082E0AtanDown ^ 2) 1 4 q11EdgeS003G010082E0AtanH2 q11EdgeS003G010082E0AtanH1 q11EdgeS003G010082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_11ddae4d9e624a55 : q11EdgeS003G010082E0AtanH0 = N3.frac (23161435316888010414237201061339902612834931915968900025064797118258109025607059414954605483361441831503614905399399303309) (((9 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082E0AtanH0_exact : hsum (-q11EdgeS003G010082E0AtanDown ^ 2) 0 6 = q11EdgeS003G010082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G010082E0AtanDown = N3.frac (111241962755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111241962755 : Int) * (111241962755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374774277584807190025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082E0AtanDown ^ 2) = (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) := pow_two q11EdgeS003G010082E0AtanDown
  have hBridge8 : (q11EdgeS003G010082E0AtanDown ^ 2) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082E0AtanDown ^ 2)) = N3.frac (-12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082E0AtanH0 = N3.frac (23161435316888010414237201061339902612834931915968900025064797118258109025607059414954605483361441831503614905399399303309) (((9 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11ddae4d9e624a55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082E0AtanH1 = N3.frac (6368890787521418281870207298269338509127383947915972333478795127808875194798413184363307126294683) (((9 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c70f2e1c0a36a10f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-12374774277584807190025 : Int) * (6368890787521418281870207298269338509127383947915972333478795127808875194798413184363307126294683 : Int) * (((9 * 2 ^ 400 : Nat) : Int) : Int) = (-78813585894166892666071486687204256132420219494111590411137090607719572544511336712202696159798651419513642355328137075 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH1) = N3.frac (-78813585894166892666071486687204256132420219494111590411137090607719572544511336712202696159798651419513642355328137075) (((9 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 400 : Nat) : Int) + (-78813585894166892666071486687204256132420219494111590411137090607719572544511336712202696159798651419513642355328137075 : Int) * 1) * (((9 * 2 ^ 400 : Nat) : Int) : Int) = (23161435316888010414237201061339902612834931915968900025064797118258109025607059414954605483361441831503614905399399303309 : Int) * 1 * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH1)) = N3.frac (23161435316888010414237201061339902612834931915968900025064797118258109025607059414954605483361441831503614905399399303309) (((9 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (23161435316888010414237201061339902612834931915968900025064797118258109025607059414954605483361441831503614905399399303309 : Int) * ((9 * 2 ^ 400 : Nat) : Int) = (23161435316888010414237201061339902612834931915968900025064797118258109025607059414954605483361441831503614905399399303309 : Int) * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082E0AtanDown ^ 2)) * q11EdgeS003G010082E0AtanH1)) = q11EdgeS003G010082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082E0AtanDown ^ 2) 0 5 q11EdgeS003G010082E0AtanH1 q11EdgeS003G010082E0AtanH0 q11EdgeS003G010082E0AtanH1_exact hBridge33
theorem q11EdgeS003G010082E0AtanP0_exact : (q11EdgeS003G010082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G010082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G010082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7875a6525544027f : q11EdgeS003G010082E0AtanP1 = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082E0AtanP1_exact : (q11EdgeS003G010082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G010082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G010082E0AtanP1 = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7875a6525544027f
  have hBridge2 : q11EdgeS003G010082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082E0AtanDown = N3.frac (111241962755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111241962755 : Int) * (111241962755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374774277584807190025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082E0AtanDown ^ 2) = (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) := pow_two q11EdgeS003G010082E0AtanDown
  have hBridge10 : (q11EdgeS003G010082E0AtanDown ^ 2) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12374774277584807190025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374774277584807190025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082E0AtanP0 * (q11EdgeS003G010082E0AtanDown ^ 2)) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12374774277584807190025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12374774277584807190025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082E0AtanP0 * (q11EdgeS003G010082E0AtanDown ^ 2)) = q11EdgeS003G010082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082E0AtanDown ^ 2) 0 q11EdgeS003G010082E0AtanP0 q11EdgeS003G010082E0AtanP1 q11EdgeS003G010082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b06f316d33b0c366 : q11EdgeS003G010082E0AtanP2 = N3.frac (153135038421174586673594041423354936459500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082E0AtanP2_exact : (q11EdgeS003G010082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G010082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G010082E0AtanP2 = N3.frac (153135038421174586673594041423354936459500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b06f316d33b0c366
  have hBridge2 : q11EdgeS003G010082E0AtanP1 = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7875a6525544027f
  have hBridge3 : q11EdgeS003G010082E0AtanDown = N3.frac (111241962755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111241962755 : Int) * (111241962755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374774277584807190025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082E0AtanDown ^ 2) = (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) := pow_two q11EdgeS003G010082E0AtanDown
  have hBridge10 : (q11EdgeS003G010082E0AtanDown ^ 2) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12374774277584807190025 : Int) * (12374774277584807190025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (153135038421174586673594041423354936459500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082E0AtanP1 * (q11EdgeS003G010082E0AtanDown ^ 2)) = N3.frac (153135038421174586673594041423354936459500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153135038421174586673594041423354936459500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (153135038421174586673594041423354936459500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082E0AtanP1 * (q11EdgeS003G010082E0AtanDown ^ 2)) = q11EdgeS003G010082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082E0AtanDown ^ 2) 1 q11EdgeS003G010082E0AtanP1 q11EdgeS003G010082E0AtanP2 q11EdgeS003G010082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c09b9ab101a032da : q11EdgeS003G010082E0AtanP3 = N3.frac (1895011534451312438807956061438730477972373438314516107720981265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082E0AtanP3_exact : (q11EdgeS003G010082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G010082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G010082E0AtanP3 = N3.frac (1895011534451312438807956061438730477972373438314516107720981265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c09b9ab101a032da
  have hBridge2 : q11EdgeS003G010082E0AtanP2 = N3.frac (153135038421174586673594041423354936459500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b06f316d33b0c366
  have hBridge3 : q11EdgeS003G010082E0AtanDown = N3.frac (111241962755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111241962755 : Int) * (111241962755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374774277584807190025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082E0AtanDown ^ 2) = (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) := pow_two q11EdgeS003G010082E0AtanDown
  have hBridge10 : (q11EdgeS003G010082E0AtanDown ^ 2) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153135038421174586673594041423354936459500625 : Int) * (12374774277584807190025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1895011534451312438807956061438730477972373438314516107720981265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082E0AtanP2 * (q11EdgeS003G010082E0AtanDown ^ 2)) = N3.frac (1895011534451312438807956061438730477972373438314516107720981265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1895011534451312438807956061438730477972373438314516107720981265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1895011534451312438807956061438730477972373438314516107720981265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082E0AtanP2 * (q11EdgeS003G010082E0AtanDown ^ 2)) = q11EdgeS003G010082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082E0AtanDown ^ 2) 2 q11EdgeS003G010082E0AtanP2 q11EdgeS003G010082E0AtanP3 q11EdgeS003G010082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d7f3cc1ab790df5e : q11EdgeS003G010082E0AtanP4 = N3.frac (23450339992254616847178266719550844075252092170618869035568419896179061588810824375390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082E0AtanP4_exact : (q11EdgeS003G010082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G010082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G010082E0AtanP4 = N3.frac (23450339992254616847178266719550844075252092170618869035568419896179061588810824375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7f3cc1ab790df5e
  have hBridge2 : q11EdgeS003G010082E0AtanP3 = N3.frac (1895011534451312438807956061438730477972373438314516107720981265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c09b9ab101a032da
  have hBridge3 : q11EdgeS003G010082E0AtanDown = N3.frac (111241962755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111241962755 : Int) * (111241962755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374774277584807190025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082E0AtanDown ^ 2) = (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) := pow_two q11EdgeS003G010082E0AtanDown
  have hBridge10 : (q11EdgeS003G010082E0AtanDown ^ 2) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1895011534451312438807956061438730477972373438314516107720981265625 : Int) * (12374774277584807190025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23450339992254616847178266719550844075252092170618869035568419896179061588810824375390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082E0AtanP3 * (q11EdgeS003G010082E0AtanDown ^ 2)) = N3.frac (23450339992254616847178266719550844075252092170618869035568419896179061588810824375390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23450339992254616847178266719550844075252092170618869035568419896179061588810824375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23450339992254616847178266719550844075252092170618869035568419896179061588810824375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082E0AtanP3 * (q11EdgeS003G010082E0AtanDown ^ 2)) = q11EdgeS003G010082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082E0AtanDown ^ 2) 3 q11EdgeS003G010082E0AtanP3 q11EdgeS003G010082E0AtanP4 q11EdgeS003G010082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aeb1d91cc5272f70 : q11EdgeS003G010082E0AtanP5 = N3.frac (290192664136770739230953757777274305266577946337172571377985804270705911353328719741742368261229092167978515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082E0AtanP5_exact : (q11EdgeS003G010082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G010082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G010082E0AtanP5 = N3.frac (290192664136770739230953757777274305266577946337172571377985804270705911353328719741742368261229092167978515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aeb1d91cc5272f70
  have hBridge2 : q11EdgeS003G010082E0AtanP4 = N3.frac (23450339992254616847178266719550844075252092170618869035568419896179061588810824375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7f3cc1ab790df5e
  have hBridge3 : q11EdgeS003G010082E0AtanDown = N3.frac (111241962755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111241962755 : Int) * (111241962755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374774277584807190025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082E0AtanDown ^ 2) = (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) := pow_two q11EdgeS003G010082E0AtanDown
  have hBridge10 : (q11EdgeS003G010082E0AtanDown ^ 2) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23450339992254616847178266719550844075252092170618869035568419896179061588810824375390625 : Int) * (12374774277584807190025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (290192664136770739230953757777274305266577946337172571377985804270705911353328719741742368261229092167978515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082E0AtanP4 * (q11EdgeS003G010082E0AtanDown ^ 2)) = N3.frac (290192664136770739230953757777274305266577946337172571377985804270705911353328719741742368261229092167978515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (290192664136770739230953757777274305266577946337172571377985804270705911353328719741742368261229092167978515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (290192664136770739230953757777274305266577946337172571377985804270705911353328719741742368261229092167978515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082E0AtanP4 * (q11EdgeS003G010082E0AtanDown ^ 2)) = q11EdgeS003G010082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082E0AtanDown ^ 2) 4 q11EdgeS003G010082E0AtanP4 q11EdgeS003G010082E0AtanP5 q11EdgeS003G010082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0e0c378be55864ed : q11EdgeS003G010082E0AtanP6 = N3.frac (3591068715703517710161174812205998864572336674415311012543322307431351876786905667827152455442418084244700828788429829132226806640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082E0AtanP6_exact : (q11EdgeS003G010082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G010082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G010082E0AtanP6 = N3.frac (3591068715703517710161174812205998864572336674415311012543322307431351876786905667827152455442418084244700828788429829132226806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0e0c378be55864ed
  have hBridge2 : q11EdgeS003G010082E0AtanP5 = N3.frac (290192664136770739230953757777274305266577946337172571377985804270705911353328719741742368261229092167978515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aeb1d91cc5272f70
  have hBridge3 : q11EdgeS003G010082E0AtanDown = N3.frac (111241962755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111241962755 : Int) * (111241962755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374774277584807190025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082E0AtanDown ^ 2) = (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanDown) := pow_two q11EdgeS003G010082E0AtanDown
  have hBridge10 : (q11EdgeS003G010082E0AtanDown ^ 2) = N3.frac (12374774277584807190025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (290192664136770739230953757777274305266577946337172571377985804270705911353328719741742368261229092167978515625 : Int) * (12374774277584807190025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3591068715703517710161174812205998864572336674415311012543322307431351876786905667827152455442418084244700828788429829132226806640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082E0AtanP5 * (q11EdgeS003G010082E0AtanDown ^ 2)) = N3.frac (3591068715703517710161174812205998864572336674415311012543322307431351876786905667827152455442418084244700828788429829132226806640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3591068715703517710161174812205998864572336674415311012543322307431351876786905667827152455442418084244700828788429829132226806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3591068715703517710161174812205998864572336674415311012543322307431351876786905667827152455442418084244700828788429829132226806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082E0AtanP5 * (q11EdgeS003G010082E0AtanDown ^ 2)) = q11EdgeS003G010082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082E0AtanDown ^ 2) 5 q11EdgeS003G010082E0AtanP5 q11EdgeS003G010082E0AtanP6 q11EdgeS003G010082E0AtanP5_exact hBridge19
def q11EdgeS003G010082E0AtanSeries : QI := ⟨((40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085 : Rat) / (117 * 2 ^ 520)), ((40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427 : Rat) / (117 * 2 ^ 520))⟩
def q11EdgeS003G010082E0AtanShifted : QI := ⟨((40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085 : Rat) / (117 * 2 ^ 520)), ((40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427 : Rat) / (117 * 2 ^ 520))⟩
def q11EdgeS003G010082E0AtanPositive : QI := ⟨((56297722140990586378345586107017089134903054030224900802139050947984411568623441804401478087680360885232498236586534074556409121865296926196200949504525246542792736878468741 : Rat) / (11157989501953125 * 2 ^ 520)), ((56297722141026104564721846603335248467064110814922942661357572711265804785451511430174643491834813064780604033054460060139361940595810137591601610280979376968930461113540987 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS003G010082E0AtanValue : QI := ⟨((101015257073 : Rat) / 68719476736), ((808122056585 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c9cbd6b894b58f4b : q11EdgeS003G010082E0AtanSeries.lo = N3.frac (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35461852436286d6 : q11EdgeS003G010082E0AtanSeries.hi = N3.frac (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082E0AtanSeries_exact : atser q11EdgeS003G010082E0AtanRatio = q11EdgeS003G010082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G010082E0AtanRatio q11EdgeS003G010082E0AtanDown q11EdgeS003G010082E0AtanUp q11EdgeS003G010082E0AtanH0 q11EdgeS003G010082E0AtanP6 q11EdgeS003G010082E0AtanSeries
    q11EdgeS003G010082E0AtanDown_exact q11EdgeS003G010082E0AtanUp_exact q11EdgeS003G010082E0AtanH0_exact q11EdgeS003G010082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082E0AtanDown = N3.frac (111241962755) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082E0AtanUp = N3.frac (27810490689) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G010082E0AtanH0 = N3.frac (23161435316888010414237201061339902612834931915968900025064797118258109025607059414954605483361441831503614905399399303309) (((9 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11ddae4d9e624a55
  have hBridge7 : q11EdgeS003G010082E0AtanP6 = N3.frac (3591068715703517710161174812205998864572336674415311012543322307431351876786905667827152455442418084244700828788429829132226806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0e0c378be55864ed
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (111241962755 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111241962755 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G010082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt14 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt15 : (111241962755 : Int) * (23161435316888010414237201061339902612834931915968900025064797118258109025607059414954605483361441831503614905399399303309 : Int) * (((9 * 2 ^ 440 : Nat) : Int) : Int) = (2576523524873597677006626842201019916852310681159173166326576727490899894703309844703452313195812284423224114954302825698072726256295 : Int) * 1099511627776 * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanH0) = N3.frac (2576523524873597677006626842201019916852310681159173166326576727490899894703309844703452313195812284423224114954302825698072726256295) (((9 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (111241962755 : Int) * (3591068715703517710161174812205998864572336674415311012543322307431351876786905667827152455442418084244700828788429829132226806640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (399477532322936400736232293506463845080328165338628589059085597947239105196828309372126495226032269574687461902200142827258188394528992919921875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanP6) = N3.frac (399477532322936400736232293506463845080328165338628589059085597947239105196828309372126495226032269574687461902200142827258188394528992919921875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (399477532322936400736232293506463845080328165338628589059085597947239105196828309372126495226032269574687461902200142827258188394528992919921875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (399477532322936400736232293506463845080328165338628589059085597947239105196828309372126495226032269574687461902200142827258188394528992919921875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanP6) / (13 : Rat)) = N3.frac (399477532322936400736232293506463845080328165338628589059085597947239105196828309372126495226032269574687461902200142827258188394528992919921875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt32 : ((2576523524873597677006626842201019916852310681159173166326576727490899894703309844703452313195812284423224114954302825698072726256295 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (399477532322936400736232293506463845080328165338628589059085597947239105196828309372126495226032269574687461902200142827258188394528992919921875 : Int) * ((9 * 2 ^ 440 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085 : Int) * ((9 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanH0) - ((q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanP6) / (13 : Rat))) = N3.frac (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt37 : ((2576523524873597677006626842201019916852310681159173166326576727490899894703309844703452313195812284423224114954302825698072726256295 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (399477532322936400736232293506463845080328165338628589059085597947239105196828309372126495226032269574687461902200142827258188394528992919921875 : Int) * ((9 * 2 ^ 440 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (40492735582838032418916835462129413345828396968840353568341772623195992979846779205032610529390367631889002405365069291290144205714198551666375638868519209835 : Int) * ((9 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanH0) + ((q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanP6) / (13 : Rat))) = N3.frac (40492735582838032418916835462129413345828396968840353568341772623195992979846779205032610529390367631889002405365069291290144205714198551666375638868519209835) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27810490689 : Int) * 1099511627776 - (111241962755 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G010082E0AtanUp - q11EdgeS003G010082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt47 : ((40492735582838032418916835462129413345828396968840353568341772623195992979846779205032610529390367631889002405365069291290144205714198551666375638868519209835 : Int) * 1099511627776 + (1 : Int) * ((117 * 2 ^ 520 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427 : Int) * ((117 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanH0) + ((q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G010082E0AtanUp - q11EdgeS003G010082E0AtanDown)) = N3.frac (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G010082E0AtanSeries.lo = N3.frac (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9cbd6b894b58f4b
  have hBridge52 : q11EdgeS003G010082E0AtanSeries.hi = N3.frac (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35461852436286d6
  have hInt53 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt54 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt55 : (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanH0) - ((q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanP6) / (13 : Rat))) = q11EdgeS003G010082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt58 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt59 : (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanH0) + ((q11EdgeS003G010082E0AtanDown * q11EdgeS003G010082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G010082E0AtanUp - q11EdgeS003G010082E0AtanDown)) = q11EdgeS003G010082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ad0c529cdfa11d37 : q11EdgeS003G010082E0AtanShifted.lo = N3.frac (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_931d682306a6c3e6 : q11EdgeS003G010082E0AtanShifted.hi = N3.frac (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082E0AtanShifted_exact : atanS q11EdgeS003G010082E0AtanReduced = q11EdgeS003G010082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G010082E0AtanReduced q11EdgeS003G010082E0AtanRatio q11EdgeS003G010082E0AtanIndex q11EdgeS003G010082E0AtanSeries q11EdgeS003G010082E0AtanShifted
    q11EdgeS003G010082E0AtanIndex_exact q11EdgeS003G010082E0AtanRatio_exact q11EdgeS003G010082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082E0AtanSeries.lo = N3.frac (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9cbd6b894b58f4b
  have hBridge5 : q11EdgeS003G010082E0AtanSeries.hi = N3.frac (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35461852436286d6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt8 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt9 : ((0 : Int) * ((117 * 2 ^ 520 : Nat) : Int) + (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085 : Int) * 1) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085 : Int) * 1 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G010082E0AtanSeries.lo) = N3.frac (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt13 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt14 : ((0 : Int) * ((117 * 2 ^ 520 : Nat) : Int) + (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427 : Int) * 1) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427 : Int) * 1 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G010082E0AtanSeries.hi) = N3.frac (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G010082E0AtanShifted.lo = N3.frac (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad0c529cdfa11d37
  have hBridge17 : q11EdgeS003G010082E0AtanShifted.hi = N3.frac (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_931d682306a6c3e6
  have hInt18 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt19 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt20 : (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G010082E0AtanSeries.lo) = q11EdgeS003G010082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt23 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt24 : (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G010082E0AtanSeries.hi) = q11EdgeS003G010082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G010082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3cbc7d79306bcbcd : q11EdgeS003G010082E0AtanPositive.lo = N3.frac (56297722140990586378345586107017089134903054030224900802139050947984411568623441804401478087680360885232498236586534074556409121865296926196200949504525246542792736878468741) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e541c21a5a181f28 : q11EdgeS003G010082E0AtanPositive.hi = N3.frac (56297722141026104564721846603335248467064110814922942661357572711265804785451511430174643491834813064780604033054460060139361940595810137591601610280979376968930461113540987) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082E0AtanPositive_exact : atanP q11EdgeS003G010082E0AtanMagnitude = q11EdgeS003G010082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G010082E0AtanMagnitude q11EdgeS003G010082E0AtanReduced q11EdgeS003G010082E0AtanShifted q11EdgeS003G010082E0AtanPositive
    q11EdgeS003G010082E0AtanReduced_exact q11EdgeS003G010082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082E0AtanMagnitude = N3.frac (751470202252113305209) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (1 : Int) * 76029228012500000000 < (751470202252113305209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 675440974239613305208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G010082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G010082E0AtanShifted.lo = N3.frac (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad0c529cdfa11d37
  have hBridge24 : q11EdgeS003G010082E0AtanShifted.hi = N3.frac (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_931d682306a6c3e6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt32 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((117 * 2 ^ 520 : Nat) : Int) - (40492735583203276999303806553201060221714197426612939551033574247846514344122947698474523106944443445947430965990769042231348780592965964820852368249355160427 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (56297722140990586378345586107017089134903054030224900802139050947984411568623441804401478087680360885232498236586534074556409121865296926196200949504525246542792736878468741 : Int) * 100000000000000000000 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082E0AtanShifted.hi) = N3.frac (56297722140990586378345586107017089134903054030224900802139050947984411568623441804401478087680360885232498236586534074556409121865296926196200949504525246542792736878468741) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt42 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((117 * 2 ^ 520 : Nat) : Int) - (40492735582830841823335022606916161164545280619628907661365677308592929439083728901139067619821669354974933824512724916975904603143307904275274116995960616085 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (56297722141026104564721846603335248467064110814922942661357572711265804785451511430174643491834813064780604033054460060139361940595810137591601610280979376968930461113540987 : Int) * 200000000000000000000 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082E0AtanShifted.lo) = N3.frac (56297722141026104564721846603335248467064110814922942661357572711265804785451511430174643491834813064780604033054460060139361940595810137591601610280979376968930461113540987) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G010082E0AtanPositive.lo = N3.frac (56297722140990586378345586107017089134903054030224900802139050947984411568623441804401478087680360885232498236586534074556409121865296926196200949504525246542792736878468741) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cbc7d79306bcbcd
  have hBridge46 : q11EdgeS003G010082E0AtanPositive.hi = N3.frac (56297722141026104564721846603335248467064110814922942661357572711265804785451511430174643491834813064780604033054460060139361940595810137591601610280979376968930461113540987) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e541c21a5a181f28
  have hInt47 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (56297722140990586378345586107017089134903054030224900802139050947984411568623441804401478087680360885232498236586534074556409121865296926196200949504525246542792736878468741 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (56297722140990586378345586107017089134903054030224900802139050947984411568623441804401478087680360885232498236586534074556409121865296926196200949504525246542792736878468741 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082E0AtanShifted.hi) = q11EdgeS003G010082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (56297722141026104564721846603335248467064110814922942661357572711265804785451511430174643491834813064780604033054460060139361940595810137591601610280979376968930461113540987 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (56297722141026104564721846603335248467064110814922942661357572711265804785451511430174643491834813064780604033054460060139361940595810137591601610280979376968930461113540987 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082E0AtanShifted.lo) = q11EdgeS003G010082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G010082E0AtanValue_exact : atanI q11EdgeS003G010082E0AtanArgument = q11EdgeS003G010082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G010082E0AtanArgument q11EdgeS003G010082E0AtanMagnitude q11EdgeS003G010082E0AtanPositive q11EdgeS003G010082E0AtanValue
    q11EdgeS003G010082E0AtanMagnitude_exact q11EdgeS003G010082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082E0AtanArgument = N3.frac (751470202252113305209) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (0 : Int) * 76029228012500000000 ≤ (751470202252113305209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751470202252113305209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G010082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082E0AtanPositive.lo = N3.frac (56297722140990586378345586107017089134903054030224900802139050947984411568623441804401478087680360885232498236586534074556409121865296926196200949504525246542792736878468741) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cbc7d79306bcbcd
  have hBridge10 : q11EdgeS003G010082E0AtanPositive.hi = N3.frac (56297722141026104564721846603335248467064110814922942661357572711265804785451511430174643491834813064780604033054460060139361940595810137591601610280979376968930461113540987) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e541c21a5a181f28
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1616244113168 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) ≤ (56297722140990586378345586107017089134903054030224900802139050947984411568623441804401478087680360885232498236586534074556409121865296926196200949504525246542792736878468741 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16260653053771284449820645863129990848298776010326229381399238917994400107573408271977420084342010398790553753115555465323560787901978427236396955866692966235230503243350016 rfl
  have hInt13 : (56297722140990586378345586107017089134903054030224900802139050947984411568623441804401478087680360885232498236586534074556409121865296926196200949504525246542792736878468741 : Int) * 1099511627776 < ((1616244113168 : Int)+1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22038017058613575429333673589752919232635935928377628655555270088730365310361284020156839995871068239874820451176897365484281113684880671487546816929006233764769496756649983 rfl
  have hBridge14 : (rdn q11EdgeS003G010082E0AtanPositive.lo) = N3.frac (1616244113168) 1099511627776 := root129_rdn_cert (1616244113168 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1616244113170 : Int)-1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) < (56297722141026104564721846603335248467064110814922942661357572711265804785451511430174643491834813064780604033054460060139361940595810137591601610280979376968930461113540987 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17014641859599949681251348502775693907076837340764666578451132879025384451354972041793788856617752132035431331824664633509761827545292218537530181312291476699720171663654911 rfl
  have hInt17 : (56297722141026104564721846603335248467064110814922942661357572711265804785451511430174643491834813064780604033054460060139361940595810137591601610280979376968930461113540987 : Int) * 1099511627776 ≤ (1616244113170 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21284028252784910197902970950107216173857874597939191458503376127699380966579720250340471223595326506629942872467788197298080074041566880186413591483407723300279828336345088 rfl
  have hBridge18 : (rup q11EdgeS003G010082E0AtanPositive.hi) = N3.frac (1616244113170) 1099511627776 := root129_rup_cert (1616244113170 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G010082E0AtanValue.lo = N3.frac (101015257073) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G010082E0AtanValue.hi = N3.frac (808122056585) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1616244113168 : Int) * 68719476736 = (101015257073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G010082E0AtanPositive.lo) = q11EdgeS003G010082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1616244113170 : Int) * 549755813888 = (808122056585 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G010082E0AtanPositive.hi) = q11EdgeS003G010082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G010082E0 : EV := ⟨⟨((52335115343 : Rat) / 1099511627776), ((52335115765 : Rat) / 1099511627776)⟩, ⟨((1915998146551 : Rat) / 2199023255552), ((1915998146905 : Rat) / 2199023255552)⟩, ⟨((101015257073 : Rat) / 68719476736), ((808122056585 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G010082E0AtU_exact : edge q11EdgeS003G010082E0U q11EdgeS003G010082Y = q11EdgeS003G010082E0 := by
  refine q11Edge082_exact q11EdgeS003G010082E0U q11EdgeS003G010082Y q11EdgeS003G010082E0LogArgument q11EdgeS003G010082E0AtanArgument q11EdgeS003G010082E0LogValue q11EdgeS003G010082E0AtanValue q11EdgeS003G010082E0
    q11EdgeS003G010082E0LogArgument_exact q11EdgeS003G010082E0AtanArgument_exact q11EdgeS003G010082E0LogValue_exact q11EdgeS003G010082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082E0U = N3.frac (751470202252113305209) (316027281943320205000) := rfl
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
  have hInt18 : (0 : Int) * 316027281943320205000 ≤ (751470202252113305209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751470202252113305209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G010082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63205456388664041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63205456388664040 rfl
  have hInt22 : (0 : Int) * 63205456388664041 ≤ (15205845602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15205845602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G010082E0LogValue.lo = N3.frac (1915998146551) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G010082E0LogValue.hi = N3.frac (1915998146905) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1915998146551 : Int) * (2199023255552 : Int) = (1915998146551 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082E0LogValue.lo) = N3.frac (1915998146551) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1915998146905 : Int) * (2199023255552 : Int) = (1915998146905 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082E0LogValue.hi) = N3.frac (1915998146905) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G010082E0AtanValue.lo = N3.frac (101015257073) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G010082E0AtanValue.hi = N3.frac (808122056585) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1915998146551 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-283025109001 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082E0LogValue.lo) - (1 : Rat)) = N3.frac (-283025109001) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751470202252113305209 : Int) * (-283025109001 : Int) * (694951342382249782339080028160000 : Int) = (-212684935903407883889379606086209 : Int) * 316027281943320205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082E0LogValue.lo) - (1 : Rat))) = N3.frac (-212684935903407883889379606086209) (694951342382249782339080028160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (135732684059033160613101568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15205845602500000 : Int) * (101015257073 : Int) * (135732684059033160613101568 : Int) = (48000700079652627233828125 : Int) * 63205456388664041 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G010082Y * q11EdgeS003G010082E0AtanValue.lo) = N3.frac (48000700079652627233828125) (135732684059033160613101568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (135732684059033160613101568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-212684935903407883889379606086209 : Int) * 135732684059033160613101568 + (48000700079652627233828125 : Int) * 694951342382249782339080028160000) * (694951342382249782339080028160000 : Int) = (33078648504413567547820393913791 : Int) * 694951342382249782339080028160000 * 135732684059033160613101568 := rfl
  have hBridge57 : ((q11EdgeS003G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082E0AtanValue.lo)) = N3.frac (33078648504413567547820393913791) (694951342382249782339080028160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1915998146905 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-283025108647 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082E0LogValue.hi) - (1 : Rat)) = N3.frac (-283025108647) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751470202252113305209 : Int) * (-283025108647 : Int) * (694951342382249782339080028160000 : Int) = (-212684935637387432292131496042223 : Int) * 316027281943320205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082E0LogValue.hi) - (1 : Rat))) = N3.frac (-212684935637387432292131496042223) (694951342382249782339080028160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15205845602500000 : Int) * (808122056585 : Int) * (1085861472472265284904812544 : Int) = (384005600637696200545703125 : Int) * 63205456388664041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G010082Y * q11EdgeS003G010082E0AtanValue.hi) = N3.frac (384005600637696200545703125) (1085861472472265284904812544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-212684935637387432292131496042223 : Int) * 1085861472472265284904812544 + (384005600637696200545703125 : Int) * 694951342382249782339080028160000) * (694951342382249782339080028160000 : Int) = (33078648770738136057118503957777 : Int) * 694951342382249782339080028160000 * 1085861472472265284904812544 := rfl
  have hBridge77 : ((q11EdgeS003G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082E0AtanValue.hi)) = N3.frac (33078648770738136057118503957777) (694951342382249782339080028160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (694951342382249782339080028160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (52335115343 : Int) * 694951342382249782339080028160000 ≤ (33078648504413567547820393913791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 370182820250932422780577766178816 rfl
  have hInt80 : (33078648504413567547820393913791 : Int) * 1099511627776 < ((52335115343 : Int)+1) * 694951342382249782339080028160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324768522131317359558502261981183 rfl
  have hBridge81 : (rdn ((q11EdgeS003G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082E0AtanValue.lo))) = N3.frac (52335115343) 1099511627776 := root129_rdn_cert (52335115343 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (694951342382249782339080028160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((52335115765 : Int)-1) * 694951342382249782339080028160000 < (33078648770738136057118503957777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 622627515722968823731307730173951 rfl
  have hInt84 : (33078648770738136057118503957777 : Int) * 1099511627776 ≤ (52335115765 : Int) * 694951342382249782339080028160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72323826659280958607772297986048 rfl
  have hBridge85 : (rup ((q11EdgeS003G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082E0AtanValue.hi))) = N3.frac (52335115765) 1099511627776 := root129_rup_cert (52335115765 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G010082E0.g.lo = N3.frac (52335115343) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (52335115343 : Int) * 1099511627776 = (52335115343 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082E0AtanValue.lo))) = q11EdgeS003G010082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G010082E0.g.hi = N3.frac (52335115765) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (52335115765 : Int) * 1099511627776 = (52335115765 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082E0AtanValue.hi))) = q11EdgeS003G010082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G010082E0.l.lo = N3.frac (1915998146551) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1915998146551 : Int) * 2199023255552 = (1915998146551 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082E0LogValue.lo) = q11EdgeS003G010082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G010082E0.l.hi = N3.frac (1915998146905) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1915998146905 : Int) * 2199023255552 = (1915998146905 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082E0LogValue.hi) = q11EdgeS003G010082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G010082E0.a.lo = N3.frac (101015257073) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (101015257073 : Int) * 68719476736 = (101015257073 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G010082E0AtanValue.lo = q11EdgeS003G010082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G010082E0.a.hi = N3.frac (808122056585) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (808122056585 : Int) * 549755813888 = (808122056585 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G010082E0AtanValue.hi = q11EdgeS003G010082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G010082E0_exact : edge (q11EdgeS003G010082X) q11EdgeS003G010082Y = q11EdgeS003G010082E0 := by
  rw [q11EdgeS003G010082E0U_exact]
  exact q11EdgeS003G010082E0AtU_exact

end Li2Lean.P0.Q11Data
end
