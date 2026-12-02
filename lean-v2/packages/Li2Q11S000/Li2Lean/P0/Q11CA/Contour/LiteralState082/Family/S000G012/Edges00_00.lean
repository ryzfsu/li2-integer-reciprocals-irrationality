/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G012.Coordinates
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
def q11EdgeS000G012082P00U : Rat := ((2695454015272761679431 : Rat) / 1250114904365912845000)
def q11EdgeS000G012082P00LogArgument : Rat := ((7266225560931657791075887664696019608483761 : Rat) / 1562787274117795418332975970135994025000000)
def q11EdgeS000G012082P00AtanArgument : Rat := ((2695454015272761679431 : Rat) / 27444716825000000000)
theorem q11EdgeS000G012082P00U_exact : q11EdgeS000G012082X - pinnedEdge 0 = q11EdgeS000G012082P00U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007982741364239890681 : Int) * 32 - (8 : Int) * 1250114904365912845000) * (1250114904365912845000 : Int) = (2695454015272761679431 : Int) * 1250114904365912845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G012082X - pinnedEdge 0) = N3.frac (2695454015272761679431) (1250114904365912845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082P00U = N3.frac (2695454015272761679431) (1250114904365912845000) := rfl
  have hInt9 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2695454015272761679431 : Int) * 1250114904365912845000 = (2695454015272761679431 : Int) * 1250114904365912845000 := rfl
  have hBridge12 : (q11EdgeS000G012082X - pinnedEdge 0) = q11EdgeS000G012082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G012082P00LogArgument_exact : q11EdgeS000G012082P00U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082P00LogArgument := by
  have hBridge1 : q11EdgeS000G012082P00U = N3.frac (2695454015272761679431) (1250114904365912845000) := rfl
  have hInt2 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695454015272761679431 : Int) * (2695454015272761679431 : Int) * (1562787274117795418332975970135994025000000 : Int) = (7265472348450053352995262664696019608483761 : Int) * 1250114904365912845000 * 1250114904365912845000 := rfl
  have hBridge6 : (q11EdgeS000G012082P00U * q11EdgeS000G012082P00U) = N3.frac (7265472348450053352995262664696019608483761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P00U ^ 2) = (q11EdgeS000G012082P00U * q11EdgeS000G012082P00U) := pow_two q11EdgeS000G012082P00U
  have hBridge8 : (q11EdgeS000G012082P00U ^ 2) = N3.frac (7265472348450053352995262664696019608483761) (1562787274117795418332975970135994025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt10 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5488943365000000 : Int) * (5488943365000000 : Int) * (62511490964711816733319038805439761 : Int) = (30128499264177523225000000000000 : Int) * 250022980873182569 * 250022980873182569 := rfl
  have hBridge14 : (q11EdgeS000G012082Y * q11EdgeS000G012082Y) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G012082Y ^ 2) = (q11EdgeS000G012082Y * q11EdgeS000G012082Y) := pow_two q11EdgeS000G012082Y
  have hBridge16 : (q11EdgeS000G012082Y ^ 2) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := hBridge15.trans hBridge14
  have hInt17 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7265472348450053352995262664696019608483761 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 1562787274117795418332975970135994025000000) * (1562787274117795418332975970135994025000000 : Int) = (7266225560931657791075887664696019608483761 : Int) * 1562787274117795418332975970135994025000000 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082P00U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (7266225560931657791075887664696019608483761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082P00LogArgument = N3.frac (7266225560931657791075887664696019608483761) (1562787274117795418332975970135994025000000) := rfl
  have hInt23 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7266225560931657791075887664696019608483761 : Int) * 1562787274117795418332975970135994025000000 = (7266225560931657791075887664696019608483761 : Int) * 1562787274117795418332975970135994025000000 := rfl
  have hBridge26 : ((q11EdgeS000G012082P00U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082P00AtanArgument_exact : q11EdgeS000G012082P00U / q11EdgeS000G012082Y = q11EdgeS000G012082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G012082P00U = N3.frac (2695454015272761679431) (1250114904365912845000) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2695454015272761679431 : Int) * 250022980873182569 * (27444716825000000000 : Int) = (2695454015272761679431 : Int) * 1250114904365912845000 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082P00U / q11EdgeS000G012082Y) = N3.frac (2695454015272761679431) (27444716825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082P00AtanArgument = N3.frac (2695454015272761679431) (27444716825000000000) := rfl
  have hInt10 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2695454015272761679431 : Int) * 27444716825000000000 = (2695454015272761679431 : Int) * 27444716825000000000 := rfl
  have hBridge13 : (q11EdgeS000G012082P00U / q11EdgeS000G012082Y) = q11EdgeS000G012082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082P00LogK : Int := 2
def q11EdgeS000G012082P00LogDown : Rat := ((1278052942105 : Rat) / 1099511627776)
def q11EdgeS000G012082P00LogUp : Rat := ((639026471053 : Rat) / 549755813888)
def q11EdgeS000G012082P00LogY : Rat := ((178541314329 : Rat) / 2377564569881)
theorem q11EdgeS000G012082P00LogK_exact : logRed q11EdgeS000G012082P00LogArgument = q11EdgeS000G012082P00LogK := by
  have hBridge1 : q11EdgeS000G012082P00LogArgument = N3.frac (7266225560931657791075887664696019608483761) (1562787274117795418332975970135994025000000) := rfl
  have hInt2 : (1562787274117795418332975970135994025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-501391654394274918383665892955946643962159 : Int) * 7266225560931657791075887664696019608483761 + (2331235297045862259673766199645285933775658 : Int) * 1562787274117795418332975970135994025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082P00LogArgument.num = (7266225560931657791075887664696019608483761 : Int) ∧ q11EdgeS000G012082P00LogArgument.den = (1562787274117795418332975970135994025000000 : Nat) := N3.canonical hInt2 (-501391654394274918383665892955946643962159) (2331235297045862259673766199645285933775658) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7266225560931657791075887664696019608483761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7266225560931657791075887664696019608483761 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7266225560931657791075887664696019608483761 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562787274117795418332975970135994025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562787274117795418332975970135994025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562787274117795418332975970135994025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6251149096471181673331903880543976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7266225560931657791075887664696019608483761 : Int) * 1 * (6251149096471181673331903880543976100000000 : Int) = (7266225560931657791075887664696019608483761 : Int) * 1562787274117795418332975970135994025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G012082P00LogArgument / pow2z (2 : Int)) = N3.frac (7266225560931657791075887664696019608483761) (6251149096471181673331903880543976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6251149096471181673331903880543976100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6251149096471181673331903880543976099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7266225560931657791075887664696019608483761 : Int) * 3 ≤ (4 : Int) * 6251149096471181673331903880543976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3205919703089753320099952528087845574548717 rfl
  have hBridge42 : (q11EdgeS000G012082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6251149096471181673331903880543976100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6251149096471181673331903880543976099999999 rfl
  have hInt45 : (2 : Int) * 6251149096471181673331903880543976100000000 ≤ (7266225560931657791075887664696019608483761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9296378489852610026563855233000106625451283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G012082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G012082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7266225560931657791075887664696019608483761 : Int) - (Nat.log2 1562787274117795418332975970135994025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G012082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G012082P00LogDown_exact : rdn (q11EdgeS000G012082P00LogArgument / pow2z q11EdgeS000G012082P00LogK) = q11EdgeS000G012082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G012082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P00LogArgument = N3.frac (7266225560931657791075887664696019608483761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251149096471181673331903880543976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7266225560931657791075887664696019608483761 : Int) * 1 * (6251149096471181673331903880543976100000000 : Int) = (7266225560931657791075887664696019608483761 : Int) * 1562787274117795418332975970135994025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P00LogArgument / pow2z q11EdgeS000G012082P00LogK) = N3.frac (7266225560931657791075887664696019608483761) (6251149096471181673331903880543976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6251149096471181673331903880543976100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278052942105 : Int) * 6251149096471181673331903880543976100000000 ≤ (7266225560931657791075887664696019608483761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5539518008244999863744685512190585872545536 rfl
  have hInt18 : (7266225560931657791075887664696019608483761 : Int) * 1099511627776 < ((1278052942105 : Int)+1) * 6251149096471181673331903880543976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 711631088226181809587218368353390227454463 rfl
  have hBridge19 : (rdn (q11EdgeS000G012082P00LogArgument / pow2z q11EdgeS000G012082P00LogK)) = N3.frac (1278052942105) 1099511627776 := root129_rdn_cert (1278052942105 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P00LogDown = N3.frac (1278052942105) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278052942105 : Int) * 1099511627776 = (1278052942105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G012082P00LogArgument / pow2z q11EdgeS000G012082P00LogK)) = q11EdgeS000G012082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P00LogUp_exact : rup (q11EdgeS000G012082P00LogArgument / pow2z q11EdgeS000G012082P00LogK) = q11EdgeS000G012082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G012082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P00LogArgument = N3.frac (7266225560931657791075887664696019608483761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251149096471181673331903880543976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7266225560931657791075887664696019608483761 : Int) * 1 * (6251149096471181673331903880543976100000000 : Int) = (7266225560931657791075887664696019608483761 : Int) * 1562787274117795418332975970135994025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P00LogArgument / pow2z q11EdgeS000G012082P00LogK) = N3.frac (7266225560931657791075887664696019608483761) (6251149096471181673331903880543976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6251149096471181673331903880543976100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278052942106 : Int)-1) * 6251149096471181673331903880543976100000000 < (7266225560931657791075887664696019608483761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5539518008244999863744685512190585872545535 rfl
  have hInt18 : (7266225560931657791075887664696019608483761 : Int) * 1099511627776 ≤ (1278052942106 : Int) * 6251149096471181673331903880543976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 711631088226181809587218368353390227454464 rfl
  have hBridge19 : (rup (q11EdgeS000G012082P00LogArgument / pow2z q11EdgeS000G012082P00LogK)) = N3.frac (1278052942106) 1099511627776 := root129_rup_cert (1278052942106 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P00LogUp = N3.frac (639026471053) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278052942106 : Int) * 549755813888 = (639026471053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G012082P00LogArgument / pow2z q11EdgeS000G012082P00LogK)) = q11EdgeS000G012082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P00LogY_exact : logCoordinate q11EdgeS000G012082P00LogDown = q11EdgeS000G012082P00LogY := by
  have hBridge1 : q11EdgeS000G012082P00LogDown = N3.frac (1278052942105) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1278052942105 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178541314329 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082P00LogDown - (1 : Rat)) = N3.frac (178541314329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1278052942105 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377564569881 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082P00LogDown + (1 : Rat)) = N3.frac (2377564569881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178541314329 : Int) * 1099511627776 * (2377564569881 : Int) = (178541314329 : Int) * 1099511627776 * (2377564569881 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082P00LogDown - (1 : Rat)) / (q11EdgeS000G012082P00LogDown + (1 : Rat))) = N3.frac (178541314329) (2377564569881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082P00LogDown = ((q11EdgeS000G012082P00LogDown - (1 : Rat)) / (q11EdgeS000G012082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082P00LogDown = N3.frac (178541314329) (2377564569881) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082P00LogY = N3.frac (178541314329) (2377564569881) := rfl
  have hInt23 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178541314329 : Int) * 2377564569881 = (178541314329 : Int) * 2377564569881 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082P00LogDown = q11EdgeS000G012082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082P00LogH0 : Rat := ((318056476656309358230332317863701997089042815714974368609866192156208954721798929565444083580404666412292241704683480836814676 : Rat) / 317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055)
def q11EdgeS000G012082P00LogH1 : Rat := ((56350026534672485268924197223713840126011394658356467704226419510732348548845869284560004649852691543 : Rat) / 168477731756079723799224014636135463817573937414892176308161740987770488650975910822771548376596049765)
def q11EdgeS000G012082P00LogH2 : Rat := ((1994987090578932982190618876577913850999301048902487989374229181295821738656 : Rat) / 9934742418984868161888712913734369144487171641261701807519778973199195140455)
def q11EdgeS000G012082P00LogH3 : Rat := ((353046057317792020771528524231739770909885384062551 : Rat) / 2460480947789503085490762754507462497852016519071917)
def q11EdgeS000G012082P00LogH4 : Rat := ((62467839131788610882377940 : Rat) / 559628515111389028703061939)
def q11EdgeS000G012082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P00LogP1 : Rat := ((31877000922326780720241 : Rat) / 5652813283953424532354161)
def q11EdgeS000G012082P00LogP2 : Rat := ((1016143187802022428724935147763525226707098081 : Rat) / 31954298023240299811568347461135876595480734013921)
def q11EdgeS000G012082P00LogP3 : Rat := ((32391597334781144116707367604623270284574605085913949001656208957521 : Rat) / 180631680345179421125249325704261257172494029841121851045814163149076275281)
def q11EdgeS000G012082P00LogP4 : Rat := ((1032546978116456223183311871011332571671309831886526944020729054404431334699370308153882561 : Rat) / 1021077162158058932116509179612942204954993560090255613988859036289518113036217641350130596221794241)
def q11EdgeS000G012082P00LogP5 : Rat := ((32914500973764005294978633917428182754595783138838417773906366356913392345929712850695827679384417100344109617201 : Rat) / 5771958546188540492793059550316135338384384384120817653962674285114792621434439671681359216292680087537551947514227082186801)
def q11EdgeS000G012082P00LogP6 : Rat := ((1049215577898600918933026492851212709189277731737002882754765489761275967179556569109287675467402880167184612232347748968972797582465441 : Rat) / 32627803944323077597711385010018008554121322356783238436257153546150742487134071498601270203608608166981953559098583052130708834536945457656491628961)
theorem q11EdgeS000G012082P00LogH6_exact : hsum (q11EdgeS000G012082P00LogY ^ 2) 6 0 = q11EdgeS000G012082P00LogH6 := by
  have hBridge1 : q11EdgeS000G012082P00LogY = N3.frac (178541314329) (2377564569881) := rfl
  have hInt2 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178541314329 : Int) * (178541314329 : Int) * (5652813283953424532354161 : Int) = (31877000922326780720241 : Int) * 2377564569881 * 2377564569881 := rfl
  have hBridge6 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) = N3.frac (31877000922326780720241) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P00LogY ^ 2) = (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) := pow_two q11EdgeS000G012082P00LogY
  have hBridge8 : (q11EdgeS000G012082P00LogY ^ 2) = N3.frac (31877000922326780720241) (5652813283953424532354161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082P00LogH5_exact : hsum (q11EdgeS000G012082P00LogY ^ 2) 5 1 = q11EdgeS000G012082P00LogH5 := by
  have hBridge1 : q11EdgeS000G012082P00LogY = N3.frac (178541314329) (2377564569881) := rfl
  have hInt2 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178541314329 : Int) * (178541314329 : Int) * (5652813283953424532354161 : Int) = (31877000922326780720241 : Int) * 2377564569881 * 2377564569881 := rfl
  have hBridge6 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) = N3.frac (31877000922326780720241) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P00LogY ^ 2) = (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) := pow_two q11EdgeS000G012082P00LogY
  have hBridge8 : (q11EdgeS000G012082P00LogY ^ 2) = N3.frac (31877000922326780720241) (5652813283953424532354161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31877000922326780720241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5652813283953424532354161 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH6)) = q11EdgeS000G012082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P00LogY ^ 2) 5 0 q11EdgeS000G012082P00LogH6 q11EdgeS000G012082P00LogH5 q11EdgeS000G012082P00LogH6_exact hBridge32
theorem q11EdgeS000G012082P00LogH4_exact : hsum (q11EdgeS000G012082P00LogY ^ 2) 4 2 = q11EdgeS000G012082P00LogH4 := by
  have hBridge1 : q11EdgeS000G012082P00LogY = N3.frac (178541314329) (2377564569881) := rfl
  have hInt2 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178541314329 : Int) * (178541314329 : Int) * (5652813283953424532354161 : Int) = (31877000922326780720241 : Int) * 2377564569881 * 2377564569881 := rfl
  have hBridge6 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) = N3.frac (31877000922326780720241) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P00LogY ^ 2) = (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) := pow_two q11EdgeS000G012082P00LogY
  have hBridge8 : (q11EdgeS000G012082P00LogY ^ 2) = N3.frac (31877000922326780720241) (5652813283953424532354161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P00LogH4 = N3.frac (62467839131788610882377940) (559628515111389028703061939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62180946123487669855895771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31877000922326780720241 : Int) * (1 : Int) * (62180946123487669855895771 : Int) = (31877000922326780720241 : Int) * 5652813283953424532354161 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH5) = N3.frac (31877000922326780720241) (62180946123487669855895771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62180946123487669855895771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559628515111389028703061939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62180946123487669855895771 + (31877000922326780720241 : Int) * 9) * (559628515111389028703061939 : Int) = (62467839131788610882377940 : Int) * 9 * 62180946123487669855895771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH5)) = N3.frac (62467839131788610882377940) (559628515111389028703061939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559628515111389028703061939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559628515111389028703061939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62467839131788610882377940 : Int) * 559628515111389028703061939 = (62467839131788610882377940 : Int) * 559628515111389028703061939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH5)) = q11EdgeS000G012082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P00LogY ^ 2) 4 1 q11EdgeS000G012082P00LogH5 q11EdgeS000G012082P00LogH4 q11EdgeS000G012082P00LogH5_exact hBridge32
theorem q11EdgeS000G012082P00LogH3_exact : hsum (q11EdgeS000G012082P00LogY ^ 2) 3 3 = q11EdgeS000G012082P00LogH3 := by
  have hBridge1 : q11EdgeS000G012082P00LogY = N3.frac (178541314329) (2377564569881) := rfl
  have hInt2 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178541314329 : Int) * (178541314329 : Int) * (5652813283953424532354161 : Int) = (31877000922326780720241 : Int) * 2377564569881 * 2377564569881 := rfl
  have hBridge6 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) = N3.frac (31877000922326780720241) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P00LogY ^ 2) = (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) := pow_two q11EdgeS000G012082P00LogY
  have hBridge8 : (q11EdgeS000G012082P00LogY ^ 2) = N3.frac (31877000922326780720241) (5652813283953424532354161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P00LogH3 = N3.frac (353046057317792020771528524231739770909885384062551) (2460480947789503085490762754507462497852016519071917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P00LogH4 = N3.frac (62467839131788610882377940) (559628515111389028703061939) := rfl
  have hInt19 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559628515111389028703061939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (351497278255643297927251822072494642550288074153131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31877000922326780720241 : Int) * (62467839131788610882377940 : Int) * (351497278255643297927251822072494642550288074153131 : Int) = (221254151735531834896671737035018337085329987060 : Int) * 5652813283953424532354161 * 559628515111389028703061939 := rfl
  have hBridge23 : ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH4) = N3.frac (221254151735531834896671737035018337085329987060) (351497278255643297927251822072494642550288074153131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (351497278255643297927251822072494642550288074153131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2460480947789503085490762754507462497852016519071917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 351497278255643297927251822072494642550288074153131 + (221254151735531834896671737035018337085329987060 : Int) * 7) * (2460480947789503085490762754507462497852016519071917 : Int) = (353046057317792020771528524231739770909885384062551 : Int) * 7 * 351497278255643297927251822072494642550288074153131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH4)) = N3.frac (353046057317792020771528524231739770909885384062551) (2460480947789503085490762754507462497852016519071917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2460480947789503085490762754507462497852016519071917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2460480947789503085490762754507462497852016519071917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353046057317792020771528524231739770909885384062551 : Int) * 2460480947789503085490762754507462497852016519071917 = (353046057317792020771528524231739770909885384062551 : Int) * 2460480947789503085490762754507462497852016519071917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH4)) = q11EdgeS000G012082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P00LogY ^ 2) 3 2 q11EdgeS000G012082P00LogH4 q11EdgeS000G012082P00LogH3 q11EdgeS000G012082P00LogH4_exact hBridge32
theorem q11EdgeS000G012082P00LogH2_exact : hsum (q11EdgeS000G012082P00LogY ^ 2) 2 4 = q11EdgeS000G012082P00LogH2 := by
  have hBridge1 : q11EdgeS000G012082P00LogY = N3.frac (178541314329) (2377564569881) := rfl
  have hInt2 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178541314329 : Int) * (178541314329 : Int) * (5652813283953424532354161 : Int) = (31877000922326780720241 : Int) * 2377564569881 * 2377564569881 := rfl
  have hBridge6 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) = N3.frac (31877000922326780720241) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P00LogY ^ 2) = (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) := pow_two q11EdgeS000G012082P00LogY
  have hBridge8 : (q11EdgeS000G012082P00LogY ^ 2) = N3.frac (31877000922326780720241) (5652813283953424532354161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P00LogH2 = N3.frac (1994987090578932982190618876577913850999301048902487989374229181295821738656) (9934742418984868161888712913734369144487171641261701807519778973199195140455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P00LogH3 = N3.frac (353046057317792020771528524231739770909885384062551) (2460480947789503085490762754507462497852016519071917) := rfl
  have hInt19 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2460480947789503085490762754507462497852016519071917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1986948483796973632377742582746873828897434328252340361503955794639839028091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31877000922326780720241 : Int) * (353046057317792020771528524231739770909885384062551 : Int) * (1986948483796973632377742582746873828897434328252340361503955794639839028091 : Int) = (1607721356391869962575258766208004420373344130029525574054677331196542113 : Int) * 5652813283953424532354161 * 2460480947789503085490762754507462497852016519071917 := rfl
  have hBridge23 : ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH3) = N3.frac (1607721356391869962575258766208004420373344130029525574054677331196542113) (1986948483796973632377742582746873828897434328252340361503955794639839028091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1986948483796973632377742582746873828897434328252340361503955794639839028091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9934742418984868161888712913734369144487171641261701807519778973199195140455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1986948483796973632377742582746873828897434328252340361503955794639839028091 + (1607721356391869962575258766208004420373344130029525574054677331196542113 : Int) * 5) * (9934742418984868161888712913734369144487171641261701807519778973199195140455 : Int) = (1994987090578932982190618876577913850999301048902487989374229181295821738656 : Int) * 5 * 1986948483796973632377742582746873828897434328252340361503955794639839028091 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH3)) = N3.frac (1994987090578932982190618876577913850999301048902487989374229181295821738656) (9934742418984868161888712913734369144487171641261701807519778973199195140455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9934742418984868161888712913734369144487171641261701807519778973199195140455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9934742418984868161888712913734369144487171641261701807519778973199195140455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1994987090578932982190618876577913850999301048902487989374229181295821738656 : Int) * 9934742418984868161888712913734369144487171641261701807519778973199195140455 = (1994987090578932982190618876577913850999301048902487989374229181295821738656 : Int) * 9934742418984868161888712913734369144487171641261701807519778973199195140455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH3)) = q11EdgeS000G012082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P00LogY ^ 2) 2 3 q11EdgeS000G012082P00LogH3 q11EdgeS000G012082P00LogH2 q11EdgeS000G012082P00LogH3_exact hBridge32
theorem q11EdgeS000G012082P00LogH1_exact : hsum (q11EdgeS000G012082P00LogY ^ 2) 1 5 = q11EdgeS000G012082P00LogH1 := by
  have hBridge1 : q11EdgeS000G012082P00LogY = N3.frac (178541314329) (2377564569881) := rfl
  have hInt2 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178541314329 : Int) * (178541314329 : Int) * (5652813283953424532354161 : Int) = (31877000922326780720241 : Int) * 2377564569881 * 2377564569881 := rfl
  have hBridge6 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) = N3.frac (31877000922326780720241) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P00LogY ^ 2) = (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) := pow_two q11EdgeS000G012082P00LogY
  have hBridge8 : (q11EdgeS000G012082P00LogY ^ 2) = N3.frac (31877000922326780720241) (5652813283953424532354161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P00LogH1 = N3.frac (56350026534672485268924197223713840126011394658356467704226419510732348548845869284560004649852691543) (168477731756079723799224014636135463817573937414892176308161740987770488650975910822771548376596049765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P00LogH2 = N3.frac (1994987090578932982190618876577913850999301048902487989374229181295821738656) (9934742418984868161888712913734369144487171641261701807519778973199195140455) := rfl
  have hInt19 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9934742418984868161888712913734369144487171641261701807519778973199195140455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56159243918693241266408004878711821272524645804964058769387246995923496216991970274257182792198683255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31877000922326780720241 : Int) * (1994987090578932982190618876577913850999301048902487989374229181295821738656 : Int) * (56159243918693241266408004878711821272524645804964058769387246995923496216991970274257182792198683255 : Int) = (63594205326414667505397448334006284495582951130802978279724171602950777284633003434273952551336096 : Int) * 5652813283953424532354161 * 9934742418984868161888712913734369144487171641261701807519778973199195140455 := rfl
  have hBridge23 : ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH2) = N3.frac (63594205326414667505397448334006284495582951130802978279724171602950777284633003434273952551336096) (56159243918693241266408004878711821272524645804964058769387246995923496216991970274257182792198683255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56159243918693241266408004878711821272524645804964058769387246995923496216991970274257182792198683255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (168477731756079723799224014636135463817573937414892176308161740987770488650975910822771548376596049765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56159243918693241266408004878711821272524645804964058769387246995923496216991970274257182792198683255 + (63594205326414667505397448334006284495582951130802978279724171602950777284633003434273952551336096 : Int) * 3) * (168477731756079723799224014636135463817573937414892176308161740987770488650975910822771548376596049765 : Int) = (56350026534672485268924197223713840126011394658356467704226419510732348548845869284560004649852691543 : Int) * 3 * 56159243918693241266408004878711821272524645804964058769387246995923496216991970274257182792198683255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH2)) = N3.frac (56350026534672485268924197223713840126011394658356467704226419510732348548845869284560004649852691543) (168477731756079723799224014636135463817573937414892176308161740987770488650975910822771548376596049765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (168477731756079723799224014636135463817573937414892176308161740987770488650975910822771548376596049765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168477731756079723799224014636135463817573937414892176308161740987770488650975910822771548376596049765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56350026534672485268924197223713840126011394658356467704226419510732348548845869284560004649852691543 : Int) * 168477731756079723799224014636135463817573937414892176308161740987770488650975910822771548376596049765 = (56350026534672485268924197223713840126011394658356467704226419510732348548845869284560004649852691543 : Int) * 168477731756079723799224014636135463817573937414892176308161740987770488650975910822771548376596049765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH2)) = q11EdgeS000G012082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P00LogY ^ 2) 1 4 q11EdgeS000G012082P00LogH2 q11EdgeS000G012082P00LogH1 q11EdgeS000G012082P00LogH2_exact hBridge32
theorem q11EdgeS000G012082P00LogH0_exact : hsum (q11EdgeS000G012082P00LogY ^ 2) 0 6 = q11EdgeS000G012082P00LogH0 := by
  have hBridge1 : q11EdgeS000G012082P00LogY = N3.frac (178541314329) (2377564569881) := rfl
  have hInt2 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178541314329 : Int) * (178541314329 : Int) * (5652813283953424532354161 : Int) = (31877000922326780720241 : Int) * 2377564569881 * 2377564569881 := rfl
  have hBridge6 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) = N3.frac (31877000922326780720241) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P00LogY ^ 2) = (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) := pow_two q11EdgeS000G012082P00LogY
  have hBridge8 : (q11EdgeS000G012082P00LogY ^ 2) = N3.frac (31877000922326780720241) (5652813283953424532354161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P00LogH0 = N3.frac (318056476656309358230332317863701997089042815714974368609866192156208954721798929565444083580404666412292241704683480836814676) (317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P00LogH1 = N3.frac (56350026534672485268924197223713840126011394658356467704226419510732348548845869284560004649852691543) (168477731756079723799224014636135463817573937414892176308161740987770488650975910822771548376596049765) := rfl
  have hInt19 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (168477731756079723799224014636135463817573937414892176308161740987770488650975910822771548376596049765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31877000922326780720241 : Int) * (56350026534672485268924197223713840126011394658356467704226419510732348548845869284560004649852691543 : Int) * (317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055 : Int) = (598756615939631126714042596314553477901674588329397641919106474895360542904747622969326684307261597726884591400991316540621 : Int) * 5652813283953424532354161 * 168477731756079723799224014636135463817573937414892176308161740987770488650975910822771548376596049765 := rfl
  have hBridge23 : ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH1) = N3.frac (598756615939631126714042596314553477901674588329397641919106474895360542904747622969326684307261597726884591400991316540621) (317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055 + (598756615939631126714042596314553477901674588329397641919106474895360542904747622969326684307261597726884591400991316540621 : Int) * 1) * (317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055 : Int) = (318056476656309358230332317863701997089042815714974368609866192156208954721798929565444083580404666412292241704683480836814676 : Int) * 1 * 317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH1)) = N3.frac (318056476656309358230332317863701997089042815714974368609866192156208954721798929565444083580404666412292241704683480836814676) (317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (318056476656309358230332317863701997089042815714974368609866192156208954721798929565444083580404666412292241704683480836814676 : Int) * 317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055 = (318056476656309358230332317863701997089042815714974368609866192156208954721798929565444083580404666412292241704683480836814676 : Int) * 317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P00LogY ^ 2) * q11EdgeS000G012082P00LogH1)) = q11EdgeS000G012082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P00LogY ^ 2) 0 5 q11EdgeS000G012082P00LogH1 q11EdgeS000G012082P00LogH0 q11EdgeS000G012082P00LogH1_exact hBridge32
theorem q11EdgeS000G012082P00LogP0_exact : (q11EdgeS000G012082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P00LogP0 := by
  have hBridge1 : q11EdgeS000G012082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082P00LogP1_exact : (q11EdgeS000G012082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P00LogP1 := by
  have hBridge1 : q11EdgeS000G012082P00LogP1 = N3.frac (31877000922326780720241) (5652813283953424532354161) := rfl
  have hBridge2 : q11EdgeS000G012082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P00LogY = N3.frac (178541314329) (2377564569881) := rfl
  have hInt4 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178541314329 : Int) * (178541314329 : Int) * (5652813283953424532354161 : Int) = (31877000922326780720241 : Int) * 2377564569881 * 2377564569881 := rfl
  have hBridge8 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) = N3.frac (31877000922326780720241) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P00LogY ^ 2) = (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) := pow_two q11EdgeS000G012082P00LogY
  have hBridge10 : (q11EdgeS000G012082P00LogY ^ 2) = N3.frac (31877000922326780720241) (5652813283953424532354161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31877000922326780720241 : Int) * (5652813283953424532354161 : Int) = (31877000922326780720241 : Int) * 1 * 5652813283953424532354161 := rfl
  have hBridge15 : (q11EdgeS000G012082P00LogP0 * (q11EdgeS000G012082P00LogY ^ 2)) = N3.frac (31877000922326780720241) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31877000922326780720241 : Int) * 5652813283953424532354161 = (31877000922326780720241 : Int) * 5652813283953424532354161 := rfl
  have hBridge19 : (q11EdgeS000G012082P00LogP0 * (q11EdgeS000G012082P00LogY ^ 2)) = q11EdgeS000G012082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P00LogY ^ 2) 0 q11EdgeS000G012082P00LogP0 q11EdgeS000G012082P00LogP1 q11EdgeS000G012082P00LogP0_exact hBridge19
theorem q11EdgeS000G012082P00LogP2_exact : (q11EdgeS000G012082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P00LogP2 := by
  have hBridge1 : q11EdgeS000G012082P00LogP2 = N3.frac (1016143187802022428724935147763525226707098081) (31954298023240299811568347461135876595480734013921) := rfl
  have hBridge2 : q11EdgeS000G012082P00LogP1 = N3.frac (31877000922326780720241) (5652813283953424532354161) := rfl
  have hBridge3 : q11EdgeS000G012082P00LogY = N3.frac (178541314329) (2377564569881) := rfl
  have hInt4 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178541314329 : Int) * (178541314329 : Int) * (5652813283953424532354161 : Int) = (31877000922326780720241 : Int) * 2377564569881 * 2377564569881 := rfl
  have hBridge8 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) = N3.frac (31877000922326780720241) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P00LogY ^ 2) = (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) := pow_two q11EdgeS000G012082P00LogY
  have hBridge10 : (q11EdgeS000G012082P00LogY ^ 2) = N3.frac (31877000922326780720241) (5652813283953424532354161) := hBridge9.trans hBridge8
  have hInt11 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31954298023240299811568347461135876595480734013921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31877000922326780720241 : Int) * (31877000922326780720241 : Int) * (31954298023240299811568347461135876595480734013921 : Int) = (1016143187802022428724935147763525226707098081 : Int) * 5652813283953424532354161 * 5652813283953424532354161 := rfl
  have hBridge15 : (q11EdgeS000G012082P00LogP1 * (q11EdgeS000G012082P00LogY ^ 2)) = N3.frac (1016143187802022428724935147763525226707098081) (31954298023240299811568347461135876595480734013921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31954298023240299811568347461135876595480734013921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31954298023240299811568347461135876595480734013921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016143187802022428724935147763525226707098081 : Int) * 31954298023240299811568347461135876595480734013921 = (1016143187802022428724935147763525226707098081 : Int) * 31954298023240299811568347461135876595480734013921 := rfl
  have hBridge19 : (q11EdgeS000G012082P00LogP1 * (q11EdgeS000G012082P00LogY ^ 2)) = q11EdgeS000G012082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P00LogY ^ 2) 1 q11EdgeS000G012082P00LogP1 q11EdgeS000G012082P00LogP2 q11EdgeS000G012082P00LogP1_exact hBridge19
theorem q11EdgeS000G012082P00LogP3_exact : (q11EdgeS000G012082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P00LogP3 := by
  have hBridge1 : q11EdgeS000G012082P00LogP3 = N3.frac (32391597334781144116707367604623270284574605085913949001656208957521) (180631680345179421125249325704261257172494029841121851045814163149076275281) := rfl
  have hBridge2 : q11EdgeS000G012082P00LogP2 = N3.frac (1016143187802022428724935147763525226707098081) (31954298023240299811568347461135876595480734013921) := rfl
  have hBridge3 : q11EdgeS000G012082P00LogY = N3.frac (178541314329) (2377564569881) := rfl
  have hInt4 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178541314329 : Int) * (178541314329 : Int) * (5652813283953424532354161 : Int) = (31877000922326780720241 : Int) * 2377564569881 * 2377564569881 := rfl
  have hBridge8 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) = N3.frac (31877000922326780720241) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P00LogY ^ 2) = (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) := pow_two q11EdgeS000G012082P00LogY
  have hBridge10 : (q11EdgeS000G012082P00LogY ^ 2) = N3.frac (31877000922326780720241) (5652813283953424532354161) := hBridge9.trans hBridge8
  have hInt11 : (31954298023240299811568347461135876595480734013921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180631680345179421125249325704261257172494029841121851045814163149076275281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1016143187802022428724935147763525226707098081 : Int) * (31877000922326780720241 : Int) * (180631680345179421125249325704261257172494029841121851045814163149076275281 : Int) = (32391597334781144116707367604623270284574605085913949001656208957521 : Int) * 31954298023240299811568347461135876595480734013921 * 5652813283953424532354161 := rfl
  have hBridge15 : (q11EdgeS000G012082P00LogP2 * (q11EdgeS000G012082P00LogY ^ 2)) = N3.frac (32391597334781144116707367604623270284574605085913949001656208957521) (180631680345179421125249325704261257172494029841121851045814163149076275281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180631680345179421125249325704261257172494029841121851045814163149076275281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180631680345179421125249325704261257172494029841121851045814163149076275281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32391597334781144116707367604623270284574605085913949001656208957521 : Int) * 180631680345179421125249325704261257172494029841121851045814163149076275281 = (32391597334781144116707367604623270284574605085913949001656208957521 : Int) * 180631680345179421125249325704261257172494029841121851045814163149076275281 := rfl
  have hBridge19 : (q11EdgeS000G012082P00LogP2 * (q11EdgeS000G012082P00LogY ^ 2)) = q11EdgeS000G012082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P00LogY ^ 2) 2 q11EdgeS000G012082P00LogP2 q11EdgeS000G012082P00LogP3 q11EdgeS000G012082P00LogP2_exact hBridge19
theorem q11EdgeS000G012082P00LogP4_exact : (q11EdgeS000G012082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P00LogP4 := by
  have hBridge1 : q11EdgeS000G012082P00LogP4 = N3.frac (1032546978116456223183311871011332571671309831886526944020729054404431334699370308153882561) (1021077162158058932116509179612942204954993560090255613988859036289518113036217641350130596221794241) := rfl
  have hBridge2 : q11EdgeS000G012082P00LogP3 = N3.frac (32391597334781144116707367604623270284574605085913949001656208957521) (180631680345179421125249325704261257172494029841121851045814163149076275281) := rfl
  have hBridge3 : q11EdgeS000G012082P00LogY = N3.frac (178541314329) (2377564569881) := rfl
  have hInt4 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178541314329 : Int) * (178541314329 : Int) * (5652813283953424532354161 : Int) = (31877000922326780720241 : Int) * 2377564569881 * 2377564569881 := rfl
  have hBridge8 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) = N3.frac (31877000922326780720241) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P00LogY ^ 2) = (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) := pow_two q11EdgeS000G012082P00LogY
  have hBridge10 : (q11EdgeS000G012082P00LogY ^ 2) = N3.frac (31877000922326780720241) (5652813283953424532354161) := hBridge9.trans hBridge8
  have hInt11 : (180631680345179421125249325704261257172494029841121851045814163149076275281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1021077162158058932116509179612942204954993560090255613988859036289518113036217641350130596221794241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32391597334781144116707367604623270284574605085913949001656208957521 : Int) * (31877000922326780720241 : Int) * (1021077162158058932116509179612942204954993560090255613988859036289518113036217641350130596221794241 : Int) = (1032546978116456223183311871011332571671309831886526944020729054404431334699370308153882561 : Int) * 180631680345179421125249325704261257172494029841121851045814163149076275281 * 5652813283953424532354161 := rfl
  have hBridge15 : (q11EdgeS000G012082P00LogP3 * (q11EdgeS000G012082P00LogY ^ 2)) = N3.frac (1032546978116456223183311871011332571671309831886526944020729054404431334699370308153882561) (1021077162158058932116509179612942204954993560090255613988859036289518113036217641350130596221794241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1021077162158058932116509179612942204954993560090255613988859036289518113036217641350130596221794241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1021077162158058932116509179612942204954993560090255613988859036289518113036217641350130596221794241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1032546978116456223183311871011332571671309831886526944020729054404431334699370308153882561 : Int) * 1021077162158058932116509179612942204954993560090255613988859036289518113036217641350130596221794241 = (1032546978116456223183311871011332571671309831886526944020729054404431334699370308153882561 : Int) * 1021077162158058932116509179612942204954993560090255613988859036289518113036217641350130596221794241 := rfl
  have hBridge19 : (q11EdgeS000G012082P00LogP3 * (q11EdgeS000G012082P00LogY ^ 2)) = q11EdgeS000G012082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P00LogY ^ 2) 3 q11EdgeS000G012082P00LogP3 q11EdgeS000G012082P00LogP4 q11EdgeS000G012082P00LogP3_exact hBridge19
theorem q11EdgeS000G012082P00LogP5_exact : (q11EdgeS000G012082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P00LogP5 := by
  have hBridge1 : q11EdgeS000G012082P00LogP5 = N3.frac (32914500973764005294978633917428182754595783138838417773906366356913392345929712850695827679384417100344109617201) (5771958546188540492793059550316135338384384384120817653962674285114792621434439671681359216292680087537551947514227082186801) := rfl
  have hBridge2 : q11EdgeS000G012082P00LogP4 = N3.frac (1032546978116456223183311871011332571671309831886526944020729054404431334699370308153882561) (1021077162158058932116509179612942204954993560090255613988859036289518113036217641350130596221794241) := rfl
  have hBridge3 : q11EdgeS000G012082P00LogY = N3.frac (178541314329) (2377564569881) := rfl
  have hInt4 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178541314329 : Int) * (178541314329 : Int) * (5652813283953424532354161 : Int) = (31877000922326780720241 : Int) * 2377564569881 * 2377564569881 := rfl
  have hBridge8 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) = N3.frac (31877000922326780720241) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P00LogY ^ 2) = (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) := pow_two q11EdgeS000G012082P00LogY
  have hBridge10 : (q11EdgeS000G012082P00LogY ^ 2) = N3.frac (31877000922326780720241) (5652813283953424532354161) := hBridge9.trans hBridge8
  have hInt11 : (1021077162158058932116509179612942204954993560090255613988859036289518113036217641350130596221794241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5771958546188540492793059550316135338384384384120817653962674285114792621434439671681359216292680087537551947514227082186801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1032546978116456223183311871011332571671309831886526944020729054404431334699370308153882561 : Int) * (31877000922326780720241 : Int) * (5771958546188540492793059550316135338384384384120817653962674285114792621434439671681359216292680087537551947514227082186801 : Int) = (32914500973764005294978633917428182754595783138838417773906366356913392345929712850695827679384417100344109617201 : Int) * 1021077162158058932116509179612942204954993560090255613988859036289518113036217641350130596221794241 * 5652813283953424532354161 := rfl
  have hBridge15 : (q11EdgeS000G012082P00LogP4 * (q11EdgeS000G012082P00LogY ^ 2)) = N3.frac (32914500973764005294978633917428182754595783138838417773906366356913392345929712850695827679384417100344109617201) (5771958546188540492793059550316135338384384384120817653962674285114792621434439671681359216292680087537551947514227082186801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5771958546188540492793059550316135338384384384120817653962674285114792621434439671681359216292680087537551947514227082186801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5771958546188540492793059550316135338384384384120817653962674285114792621434439671681359216292680087537551947514227082186801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32914500973764005294978633917428182754595783138838417773906366356913392345929712850695827679384417100344109617201 : Int) * 5771958546188540492793059550316135338384384384120817653962674285114792621434439671681359216292680087537551947514227082186801 = (32914500973764005294978633917428182754595783138838417773906366356913392345929712850695827679384417100344109617201 : Int) * 5771958546188540492793059550316135338384384384120817653962674285114792621434439671681359216292680087537551947514227082186801 := rfl
  have hBridge19 : (q11EdgeS000G012082P00LogP4 * (q11EdgeS000G012082P00LogY ^ 2)) = q11EdgeS000G012082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P00LogY ^ 2) 4 q11EdgeS000G012082P00LogP4 q11EdgeS000G012082P00LogP5 q11EdgeS000G012082P00LogP4_exact hBridge19
theorem q11EdgeS000G012082P00LogP6_exact : (q11EdgeS000G012082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P00LogP6 := by
  have hBridge1 : q11EdgeS000G012082P00LogP6 = N3.frac (1049215577898600918933026492851212709189277731737002882754765489761275967179556569109287675467402880167184612232347748968972797582465441) (32627803944323077597711385010018008554121322356783238436257153546150742487134071498601270203608608166981953559098583052130708834536945457656491628961) := rfl
  have hBridge2 : q11EdgeS000G012082P00LogP5 = N3.frac (32914500973764005294978633917428182754595783138838417773906366356913392345929712850695827679384417100344109617201) (5771958546188540492793059550316135338384384384120817653962674285114792621434439671681359216292680087537551947514227082186801) := rfl
  have hBridge3 : q11EdgeS000G012082P00LogY = N3.frac (178541314329) (2377564569881) := rfl
  have hInt4 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178541314329 : Int) * (178541314329 : Int) * (5652813283953424532354161 : Int) = (31877000922326780720241 : Int) * 2377564569881 * 2377564569881 := rfl
  have hBridge8 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) = N3.frac (31877000922326780720241) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P00LogY ^ 2) = (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) := pow_two q11EdgeS000G012082P00LogY
  have hBridge10 : (q11EdgeS000G012082P00LogY ^ 2) = N3.frac (31877000922326780720241) (5652813283953424532354161) := hBridge9.trans hBridge8
  have hInt11 : (5771958546188540492793059550316135338384384384120817653962674285114792621434439671681359216292680087537551947514227082186801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32627803944323077597711385010018008554121322356783238436257153546150742487134071498601270203608608166981953559098583052130708834536945457656491628961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32914500973764005294978633917428182754595783138838417773906366356913392345929712850695827679384417100344109617201 : Int) * (31877000922326780720241 : Int) * (32627803944323077597711385010018008554121322356783238436257153546150742487134071498601270203608608166981953559098583052130708834536945457656491628961 : Int) = (1049215577898600918933026492851212709189277731737002882754765489761275967179556569109287675467402880167184612232347748968972797582465441 : Int) * 5771958546188540492793059550316135338384384384120817653962674285114792621434439671681359216292680087537551947514227082186801 * 5652813283953424532354161 := rfl
  have hBridge15 : (q11EdgeS000G012082P00LogP5 * (q11EdgeS000G012082P00LogY ^ 2)) = N3.frac (1049215577898600918933026492851212709189277731737002882754765489761275967179556569109287675467402880167184612232347748968972797582465441) (32627803944323077597711385010018008554121322356783238436257153546150742487134071498601270203608608166981953559098583052130708834536945457656491628961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32627803944323077597711385010018008554121322356783238436257153546150742487134071498601270203608608166981953559098583052130708834536945457656491628961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32627803944323077597711385010018008554121322356783238436257153546150742487134071498601270203608608166981953559098583052130708834536945457656491628961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1049215577898600918933026492851212709189277731737002882754765489761275967179556569109287675467402880167184612232347748968972797582465441 : Int) * 32627803944323077597711385010018008554121322356783238436257153546150742487134071498601270203608608166981953559098583052130708834536945457656491628961 = (1049215577898600918933026492851212709189277731737002882754765489761275967179556569109287675467402880167184612232347748968972797582465441 : Int) * 32627803944323077597711385010018008554121322356783238436257153546150742487134071498601270203608608166981953559098583052130708834536945457656491628961 := rfl
  have hBridge19 : (q11EdgeS000G012082P00LogP5 * (q11EdgeS000G012082P00LogY ^ 2)) = q11EdgeS000G012082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P00LogY ^ 2) 5 q11EdgeS000G012082P00LogP5 q11EdgeS000G012082P00LogP6 q11EdgeS000G012082P00LogP5_exact hBridge19
def q11EdgeS000G012082P00LogPositive : QI := ⟨((844846062599 : Rat) / 549755813888), ((105605757825 : Rat) / 68719476736)⟩
theorem q11EdgeS000G012082P00LogPositive_exact : logPos q11EdgeS000G012082P00LogArgument q11EdgeS000G012082P00LogK = q11EdgeS000G012082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082P00LogArgument q11EdgeS000G012082P00LogK q11EdgeS000G012082P00LogDown q11EdgeS000G012082P00LogUp q11EdgeS000G012082P00LogY q11EdgeS000G012082P00LogH0 q11EdgeS000G012082P00LogP6 q11EdgeS000G012082P00LogPositive
    q11EdgeS000G012082P00LogDown_exact q11EdgeS000G012082P00LogUp_exact q11EdgeS000G012082P00LogY_exact q11EdgeS000G012082P00LogH0_exact q11EdgeS000G012082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P00LogDown = N3.frac (1278052942105) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082P00LogUp = N3.frac (639026471053) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G012082P00LogY = N3.frac (178541314329) (2377564569881) := rfl
  have hBridge7 : q11EdgeS000G012082P00LogH0 = N3.frac (318056476656309358230332317863701997089042815714974368609866192156208954721798929565444083580404666412292241704683480836814676) (317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055) := rfl
  have hBridge8 : q11EdgeS000G012082P00LogP6 = N3.frac (1049215577898600918933026492851212709189277731737002882754765489761275967179556569109287675467402880167184612232347748968972797582465441) (32627803944323077597711385010018008554121322356783238436257153546150742487134071498601270203608608166981953559098583052130708834536945457656491628961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1278052942105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278052942104 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377564569881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377564569880 rfl
  have hInt15 : (0 : Int) * 2377564569881 ≤ (178541314329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178541314329 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G012082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (754776227603184564177327532554917087635902928622355170147998845005459809383020731058273352464369864885422421849004645988319273605318737455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178541314329 : Int) * (318056476656309358230332317863701997089042815714974368609866192156208954721798929565444083580404666412292241704683480836814676 : Int) * (754776227603184564177327532554917087635902928622355170147998845005459809383020731058273352464369864885422421849004645988319273605318737455 : Int) = (56786221373068380028866025545830360041859836362306459618152430584392017253989231431879683503002377290935457835603936143539577022836292404 : Int) * 2377564569881 * 317457720040369727103618275267387443611141141126644970967947085681313594178894181942474756896097404814565357113282489520274055 := rfl
  have hBridge21 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogH0) = N3.frac (56786221373068380028866025545830360041859836362306459618152430584392017253989231431879683503002377290935457835603936143539577022836292404) (754776227603184564177327532554917087635902928622355170147998845005459809383020731058273352464369864885422421849004645988319273605318737455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754776227603184564177327532554917087635902928622355170147998845005459809383020731058273352464369864885422421849004645988319273605318737455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (754776227603184564177327532554917087635902928622355170147998845005459809383020731058273352464369864885422421849004645988319273605318737455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (56786221373068380028866025545830360041859836362306459618152430584392017253989231431879683503002377290935457835603936143539577022836292404 : Int) * (754776227603184564177327532554917087635902928622355170147998845005459809383020731058273352464369864885422421849004645988319273605318737455 : Int) = (113572442746136760057732051091660720083719672724612919236304861168784034507978462863759367006004754581870915671207872287079154045672584808 : Int) * 1 * 754776227603184564177327532554917087635902928622355170147998845005459809383020731058273352464369864885422421849004645988319273605318737455 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogH0)) = N3.frac (113572442746136760057732051091660720083719672724612919236304861168784034507978462863759367006004754581870915671207872287079154045672584808) (754776227603184564177327532554917087635902928622355170147998845005459809383020731058273352464369864885422421849004645988319273605318737455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32627803944323077597711385010018008554121322356783238436257153546150742487134071498601270203608608166981953559098583052130708834536945457656491628961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77574710651046093260304855851320257384043640499096289515450006306463263944611710878952230084762961770599512239627339728415704950777479524836613218058137007923641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178541314329 : Int) * (1049215577898600918933026492851212709189277731737002882754765489761275967179556569109287675467402880167184612232347748968972797582465441 : Int) * (77574710651046093260304855851320257384043640499096289515450006306463263944611710878952230084762961770599512239627339728415704950777479524836613218058137007923641 : Int) = (187328328292477491956549730359432839740202502258536370850297718730149603628318696988178142418911319621209227923547577830304957921421453600360604089 : Int) * 2377564569881 * 32627803944323077597711385010018008554121322356783238436257153546150742487134071498601270203608608166981953559098583052130708834536945457656491628961 := rfl
  have hBridge31 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogP6) = N3.frac (187328328292477491956549730359432839740202502258536370850297718730149603628318696988178142418911319621209227923547577830304957921421453600360604089) (77574710651046093260304855851320257384043640499096289515450006306463263944611710878952230084762961770599512239627339728415704950777479524836613218058137007923641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377564569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178541314329 : Int) * (178541314329 : Int) * (5652813283953424532354161 : Int) = (31877000922326780720241 : Int) * 2377564569881 * 2377564569881 := rfl
  have hBridge36 : (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) = N3.frac (31877000922326780720241) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G012082P00LogY ^ 2) = (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogY) := pow_two q11EdgeS000G012082P00LogY
  have hBridge38 : (q11EdgeS000G012082P00LogY ^ 2) = N3.frac (31877000922326780720241) (5652813283953424532354161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5652813283953424532354161 - (31877000922326780720241 : Int) * 1) * (5652813283953424532354161 : Int) = (5620936283031097751633920 : Int) * 1 * 5652813283953424532354161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G012082P00LogY ^ 2)) = N3.frac (5620936283031097751633920) (5652813283953424532354161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77574710651046093260304855851320257384043640499096289515450006306463263944611710878952230084762961770599512239627339728415704950777479524836613218058137007923641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5652813283953424532354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77137256060074147032637696005433417424099384360245725616839009933825288479086761490276279979734485296429297868675018487708336126066349818264636510216247595499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5620936283031097751633920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (187328328292477491956549730359432839740202502258536370850297718730149603628318696988178142418911319621209227923547577830304957921421453600360604089 : Int) * 5652813283953424532354161 * (77137256060074147032637696005433417424099384360245725616839009933825288479086761490276279979734485296429297868675018487708336126066349818264636510216247595499520 : Int) = (187328328292477491956549730359432839740202502258536370850297718730149603628318696988178142418911319621209227923547577830304957921421453600360604089 : Int) * 77574710651046093260304855851320257384043640499096289515450006306463263944611710878952230084762961770599512239627339728415704950777479524836613218058137007923641 * (5620936283031097751633920 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogP6) / ((1 : Rat) - (q11EdgeS000G012082P00LogY ^ 2))) = N3.frac (187328328292477491956549730359432839740202502258536370850297718730149603628318696988178142418911319621209227923547577830304957921421453600360604089) (77137256060074147032637696005433417424099384360245725616839009933825288479086761490276279979734485296429297868675018487708336126066349818264636510216247595499520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77137256060074147032637696005433417424099384360245725616839009933825288479086761490276279979734485296429297868675018487708336126066349818264636510216247595499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38568628030037073516318848002716708712049692180122862808419504966912644239543380745138139989867242648214648934337509243854168063033174909132318255108123797749760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (187328328292477491956549730359432839740202502258536370850297718730149603628318696988178142418911319621209227923547577830304957921421453600360604089 : Int) * (38568628030037073516318848002716708712049692180122862808419504966912644239543380745138139989867242648214648934337509243854168063033174909132318255108123797749760 : Int) = (187328328292477491956549730359432839740202502258536370850297718730149603628318696988178142418911319621209227923547577830304957921421453600360604089 : Int) * 1 * 77137256060074147032637696005433417424099384360245725616839009933825288479086761490276279979734485296429297868675018487708336126066349818264636510216247595499520 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogP6) / ((1 : Rat) - (q11EdgeS000G012082P00LogY ^ 2)))) = N3.frac (187328328292477491956549730359432839740202502258536370850297718730149603628318696988178142418911319621209227923547577830304957921421453600360604089) (38568628030037073516318848002716708712049692180122862808419504966912644239543380745138139989867242648214648934337509243854168063033174909132318255108123797749760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G012082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G012082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G012082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G012082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((639026471053 : Int) * 1099511627776 - (1278052942105 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G012082P00LogUp - q11EdgeS000G012082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278052942105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1278052942105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1278052942105 : Int) = (1 : Int) * 1099511627776 * (1278052942105 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G012082P00LogUp - q11EdgeS000G012082P00LogDown) / q11EdgeS000G012082P00LogDown) = N3.frac (1) (1278052942105) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (754776227603184564177327532554917087635902928622355170147998845005459809383020731058273352464369864885422421849004645988319273605318737455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38568628030037073516318848002716708712049692180122862808419504966912644239543380745138139989867242648214648934337509243854168063033174909132318255108123797749760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (424254908330407808679507328029883795832546613981351490892614554636039086634977188196519539888539669130361138277712601682395848693364924000455500806189361775247360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((113572442746136760057732051091660720083719672724612919236304861168784034507978462863759367006004754581870915671207872287079154045672584808 : Int) * 38568628030037073516318848002716708712049692180122862808419504966912644239543380745138139989867242648214648934337509243854168063033174909132318255108123797749760 - (187328328292477491956549730359432839740202502258536370850297718730149603628318696988178142418911319621209227923547577830304957921421453600360604089 : Int) * 754776227603184564177327532554917087635902928622355170147998845005459809383020731058273352464369864885422421849004645988319273605318737455) * (424254908330407808679507328029883795832546613981351490892614554636039086634977188196519539888539669130361138277712601682395848693364924000455500806189361775247360 : Int) = (63838346418421151418943604823086339165951241348396057980230928505948277430295467090709409363529414720174733296881695963282664997862141999033861830662229210303757 : Int) * 754776227603184564177327532554917087635902928622355170147998845005459809383020731058273352464369864885422421849004645988319273605318737455 * 38568628030037073516318848002716708712049692180122862808419504966912644239543380745138139989867242648214648934337509243854168063033174909132318255108123797749760 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogP6) / ((1 : Rat) - (q11EdgeS000G012082P00LogY ^ 2))))) = N3.frac (63838346418421151418943604823086339165951241348396057980230928505948277430295467090709409363529414720174733296881695963282664997862141999033861830662229210303757) (424254908330407808679507328029883795832546613981351490892614554636039086634977188196519539888539669130361138277712601682395848693364924000455500806189361775247360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G012082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (424254908330407808679507328029883795832546613981351490892614554636039086634977188196519539888539669130361138277712601682395848693364924000455500806189361775247360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (40460100968399792545271618655193690856222783468375348176251845801929386771676749057437852848867384827648271396418819587936005467735760116620588379496513536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((63838346418421151418943604823086339165951241348396057980230928505948277430295467090709409363529414720174733296881695963282664997862141999033861830662229210303757 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 424254908330407808679507328029883795832546613981351490892614554636039086634977188196519539888539669130361138277712601682395848693364924000455500806189361775247360) * (40460100968399792545271618655193690856222783468375348176251845801929386771676749057437852848867384827648271396418819587936005467735760116620588379496513536000000000000000000000 : Int) = (62177708960943375103455162415624951815188075533662825846860970394439672909117206400533653364151051960240375661984685052895236184786390502897170551101444647507815363765608865149 : Int) * 424254908330407808679507328029883795832546613981351490892614554636039086634977188196519539888539669130361138277712601682395848693364924000455500806189361775247360 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogP6) / ((1 : Rat) - (q11EdgeS000G012082P00LogY ^ 2))))) + ((q11EdgeS000G012082P00LogK : Rat) * L2.lo)) = N3.frac (62177708960943375103455162415624951815188075533662825846860970394439672909117206400533653364151051960240375661984685052895236184786390502897170551101444647507815363765608865149) (40460100968399792545271618655193690856222783468375348176251845801929386771676749057437852848867384827648271396418819587936005467735760116620588379496513536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (754776227603184564177327532554917087635902928622355170147998845005459809383020731058273352464369864885422421849004645988319273605318737455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38568628030037073516318848002716708712049692180122862808419504966912644239543380745138139989867242648214648934337509243854168063033174909132318255108123797749760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (84850981666081561735901465605976759166509322796270298178522910927207817326995437639303907977707933826072227655542520336479169738672984800091100161237872355049472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((113572442746136760057732051091660720083719672724612919236304861168784034507978462863759367006004754581870915671207872287079154045672584808 : Int) * 38568628030037073516318848002716708712049692180122862808419504966912644239543380745138139989867242648214648934337509243854168063033174909132318255108123797749760 + (187328328292477491956549730359432839740202502258536370850297718730149603628318696988178142418911319621209227923547577830304957921421453600360604089 : Int) * 754776227603184564177327532554917087635902928622355170147998845005459809383020731058273352464369864885422421849004645988319273605318737455) * (84850981666081561735901465605976759166509322796270298178522910927207817326995437639303907977707933826072227655542520336479169738672984800091100161237872355049472 : Int) = (12767669283685054528433207865581876652003829774174068487056123261221396796021506076397846474972630927861589869182672513259396608914881741621626620528287428718743 : Int) * 754776227603184564177327532554917087635902928622355170147998845005459809383020731058273352464369864885422421849004645988319273605318737455 * 38568628030037073516318848002716708712049692180122862808419504966912644239543380745138139989867242648214648934337509243854168063033174909132318255108123797749760 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogP6) / ((1 : Rat) - (q11EdgeS000G012082P00LogY ^ 2))))) = N3.frac (12767669283685054528433207865581876652003829774174068487056123261221396796021506076397846474972630927861589869182672513259396608914881741621626620528287428718743) (84850981666081561735901465605976759166509322796270298178522910927207817326995437639303907977707933826072227655542520336479169738672984800091100161237872355049472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (84850981666081561735901465605976759166509322796270298178522910927207817326995437639303907977707933826072227655542520336479169738672984800091100161237872355049472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278052942105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (424254908330407808679507328029883795832546613981351490892614554636039086634977188196519539888539669130361138277712601682395848693364924000455500806189361775247360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((12767669283685054528433207865581876652003829774174068487056123261221396796021506076397846474972630927861589869182672513259396608914881741621626620528287428718743 : Int) * 1278052942105 + (1 : Int) * 84850981666081561735901465605976759166509322796270298178522910927207817326995437639303907977707933826072227655542520336479169738672984800091100161237872355049472) * (424254908330407808679507328029883795832546613981351490892614554636039086634977188196519539888539669130361138277712601682395848693364924000455500806189361775247360 : Int) = (63838346418757226737613481777173371473472332278526049984348252815831878241267898799038061095767888900459974902386279362609209942972810129229804269517621235413747 : Int) * 84850981666081561735901465605976759166509322796270298178522910927207817326995437639303907977707933826072227655542520336479169738672984800091100161237872355049472 * 1278052942105 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogP6) / ((1 : Rat) - (q11EdgeS000G012082P00LogY ^ 2))))) + ((q11EdgeS000G012082P00LogUp - q11EdgeS000G012082P00LogDown) / q11EdgeS000G012082P00LogDown)) = N3.frac (63838346418757226737613481777173371473472332278526049984348252815831878241267898799038061095767888900459974902386279362609209942972810129229804269517621235413747) (424254908330407808679507328029883795832546613981351490892614554636039086634977188196519539888539669130361138277712601682395848693364924000455500806189361775247360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G012082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (424254908330407808679507328029883795832546613981351490892614554636039086634977188196519539888539669130361138277712601682395848693364924000455500806189361775247360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (40460100968399792545271618655193690856222783468375348176251845801929386771676749057437852848867384827648271396418819587936005467735760116620588379496513536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((63838346418757226737613481777173371473472332278526049984348252815831878241267898799038061095767888900459974902386279362609209942972810129229804269517621235413747 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 424254908330407808679507328029883795832546613981351490892614554636039086634977188196519539888539669130361138277712601682395848693364924000455500806189361775247360) * (40460100968399792545271618655193690856222783468375348176251845801929386771676749057437852848867384827648271396418819587936005467735760116620588379496513536000000000000000000000 : Int) = (62177708960975425743515433370782026545572912263302809939171152731041531409860849285512971020239731136254158228558940303595926189294036427804924889961205110565419295346379235971 : Int) * 424254908330407808679507328029883795832546613981351490892614554636039086634977188196519539888539669130361138277712601682395848693364924000455500806189361775247360 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogP6) / ((1 : Rat) - (q11EdgeS000G012082P00LogY ^ 2))))) + ((q11EdgeS000G012082P00LogUp - q11EdgeS000G012082P00LogDown) / q11EdgeS000G012082P00LogDown)) + ((q11EdgeS000G012082P00LogK : Rat) * L2.hi)) = N3.frac (62177708960975425743515433370782026545572912263302809939171152731041531409860849285512971020239731136254158228558940303595926189294036427804924889961205110565419295346379235971) (40460100968399792545271618655193690856222783468375348176251845801929386771676749057437852848867384827648271396418819587936005467735760116620588379496513536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (40460100968399792545271618655193690856222783468375348176251845801929386771676749057437852848867384827648271396418819587936005467735760116620588379496513536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689692125198 : Int) * 40460100968399792545271618655193690856222783468375348176251845801929386771676749057437852848867384827648271396418819587936005467735760116620588379496513536000000000000000000000 ≤ (62177708960943375103455162415624951815188075533662825846860970394439672909117206400533653364151051960240375661984685052895236184786390502897170551101444647507815363765608865149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8128661441019077786596743466511587976330046137936451221049436773074411874614096473131448449142432080524229269398077929075616137484935793593508211066932167586172247713066778624 rfl
  have hInt114 : (62177708960943375103455162415624951815188075533662825846860970394439672909117206400533653364151051960240375661984685052895236184786390502897170551101444647507815363765608865149 : Int) * 1099511627776 < ((1689692125198 : Int)+1) * 40460100968399792545271618655193690856222783468375348176251845801929386771676749057437852848867384827648271396418819587936005467735760116620588379496513536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32331439527380714758674875188682102879892737330438896955202409028854974897062652584306404399724952747124042127020741658860389330250824323027080168429581368413827752286933221375 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogP6) / ((1 : Rat) - (q11EdgeS000G012082P00LogY ^ 2))))) + ((q11EdgeS000G012082P00LogK : Rat) * L2.lo))) = N3.frac (1689692125198) 1099511627776 := root129_rdn_cert (1689692125198 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (40460100968399792545271618655193690856222783468375348176251845801929386771676749057437852848867384827648271396418819587936005467735760116620588379496513536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689692125200 : Int)-1) * 40460100968399792545271618655193690856222783468375348176251845801929386771676749057437852848867384827648271396418819587936005467735760116620588379496513536000000000000000000000 < (62177708960975425743515433370782026545572912263302809939171152731041531409860849285512971020239731136254158228558940303595926189294036427804924889961205110565419295346379235971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2908611896550477893694663379226056634558598460275528261270175550610720050587643555534193825023532037866436545809889763714159002927211441394838353484031498256335490281421930495 rfl
  have hInt118 : (62177708960975425743515433370782026545572912263302809939171152731041531409860849285512971020239731136254158228558940303595926189294036427804924889961205110565419295346379235971 : Int) * 1099511627776 ≤ (1689692125200 : Int) * 40460100968399792545271618655193690856222783468375348176251845801929386771676749057437852848867384827648271396418819587936005467735760116620588379496513536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37551489071849314651576955275967634221664185008099819914981670251318666721089105501903659023843852789781834850608929824221846464808548675225750026012482037743664509718578069504 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogP6) / ((1 : Rat) - (q11EdgeS000G012082P00LogY ^ 2))))) + ((q11EdgeS000G012082P00LogUp - q11EdgeS000G012082P00LogDown) / q11EdgeS000G012082P00LogDown)) + ((q11EdgeS000G012082P00LogK : Rat) * L2.hi))) = N3.frac (1689692125200) 1099511627776 := root129_rup_cert (1689692125200 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G012082P00LogPositive.lo = N3.frac (844846062599) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G012082P00LogPositive.hi = N3.frac (105605757825) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689692125198 : Int) * 549755813888 = (844846062599 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogP6) / ((1 : Rat) - (q11EdgeS000G012082P00LogY ^ 2))))) + ((q11EdgeS000G012082P00LogK : Rat) * L2.lo))) = q11EdgeS000G012082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689692125200 : Int) * 68719476736 = (105605757825 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082P00LogY * q11EdgeS000G012082P00LogP6) / ((1 : Rat) - (q11EdgeS000G012082P00LogY ^ 2))))) + ((q11EdgeS000G012082P00LogUp - q11EdgeS000G012082P00LogDown) / q11EdgeS000G012082P00LogDown)) + ((q11EdgeS000G012082P00LogK : Rat) * L2.hi))) = q11EdgeS000G012082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G012082P00LogValue : QI := ⟨((844846062599 : Rat) / 549755813888), ((105605757825 : Rat) / 68719476736)⟩
theorem q11EdgeS000G012082P00LogValue_exact : logI q11EdgeS000G012082P00LogArgument = q11EdgeS000G012082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082P00LogArgument q11EdgeS000G012082P00LogK q11EdgeS000G012082P00LogPositive q11EdgeS000G012082P00LogValue q11EdgeS000G012082P00LogK_exact q11EdgeS000G012082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P00LogArgument = N3.frac (7266225560931657791075887664696019608483761) (1562787274117795418332975970135994025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562787274117795418332975970135994025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562787274117795418332975970135994024999999 rfl
  have hInt7 : (0 : Int) * 1562787274117795418332975970135994025000000 < (7266225560931657791075887664696019608483761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7266225560931657791075887664696019608483760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P00LogPositive.lo = N3.frac (844846062599) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G012082P00LogPositive.hi = N3.frac (105605757825) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G012082P00LogValue.lo = N3.frac (844846062599) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G012082P00LogValue.hi = N3.frac (105605757825) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844846062599 : Int) * 549755813888 = (844846062599 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G012082P00LogPositive.lo = q11EdgeS000G012082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (105605757825 : Int) * 68719476736 = (105605757825 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G012082P00LogPositive.hi = q11EdgeS000G012082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082P00AtanMagnitude : Rat := ((2695454015272761679431 : Rat) / 27444716825000000000)
def q11EdgeS000G012082P00AtanReduced : Rat := ((27444716825000000000 : Rat) / 2695454015272761679431)
def q11EdgeS000G012082P00AtanRatio : Rat := ((27444716825000000000 : Rat) / 2695454015272761679431)
def q11EdgeS000G012082P00AtanDown : Rat := ((11195065877 : Rat) / 1099511627776)
def q11EdgeS000G012082P00AtanUp : Rat := ((5597532939 : Rat) / 549755813888)
def q11EdgeS000G012082P00AtanIndex : Nat := 0
theorem q11EdgeS000G012082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082P00AtanArgument = q11EdgeS000G012082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082P00AtanArgument = N3.frac (2695454015272761679431) (27444716825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (0 : Int) * 27444716825000000000 ≤ (2695454015272761679431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695454015272761679431 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082P00AtanMagnitude = N3.frac (2695454015272761679431) (27444716825000000000) := rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695454015272761679431 : Int) * 27444716825000000000 = (2695454015272761679431 : Int) * 27444716825000000000 := rfl
  have hBridge11 : q11EdgeS000G012082P00AtanArgument = q11EdgeS000G012082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082P00AtanMagnitude = q11EdgeS000G012082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G012082P00AtanMagnitude = N3.frac (2695454015272761679431) (27444716825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (1 : Int) * 27444716825000000000 < (2695454015272761679431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2668009298447761679430 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2695454015272761679431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695454015272761679431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27444716825000000000 * (2695454015272761679431 : Int) = (27444716825000000000 : Int) * 1 * (2695454015272761679431 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082P00AtanMagnitude) = N3.frac (27444716825000000000) (2695454015272761679431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082P00AtanReduced = N3.frac (27444716825000000000) (2695454015272761679431) := rfl
  have hInt14 : (2695454015272761679431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2695454015272761679431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27444716825000000000 : Int) * 2695454015272761679431 = (27444716825000000000 : Int) * 2695454015272761679431 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082P00AtanMagnitude) = q11EdgeS000G012082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082P00AtanIndex_exact : atIdx q11EdgeS000G012082P00AtanReduced = q11EdgeS000G012082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G012082P00AtanReduced = N3.frac (27444716825000000000) (2695454015272761679431) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2695454015272761679431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2695454015272761679430 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27444716825000000000 : Int) * 8 < (1 : Int) * 2695454015272761679431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2475896280672761679430 rfl
  have hBridge13 : q11EdgeS000G012082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082P00AtanIndex]
theorem q11EdgeS000G012082P00AtanRatio_exact : (q11EdgeS000G012082P00AtanReduced - (q11EdgeS000G012082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082P00AtanReduced * ((q11EdgeS000G012082P00AtanIndex : Rat) / 4)) = q11EdgeS000G012082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G012082P00AtanReduced = N3.frac (27444716825000000000) (2695454015272761679431) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2695454015272761679431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2695454015272761679431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27444716825000000000 : Int) * 1 - (0 : Int) * 2695454015272761679431) * (2695454015272761679431 : Int) = (27444716825000000000 : Int) * 2695454015272761679431 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082P00AtanReduced - ((q11EdgeS000G012082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (27444716825000000000) (2695454015272761679431) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2695454015272761679431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27444716825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2695454015272761679431 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082P00AtanReduced * ((q11EdgeS000G012082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082P00AtanReduced * ((q11EdgeS000G012082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2695454015272761679431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2695454015272761679431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27444716825000000000 : Int) * 1 * (2695454015272761679431 : Int) = (27444716825000000000 : Int) * 2695454015272761679431 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P00AtanReduced - ((q11EdgeS000G012082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P00AtanReduced * ((q11EdgeS000G012082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27444716825000000000) (2695454015272761679431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082P00AtanRatio = N3.frac (27444716825000000000) (2695454015272761679431) := rfl
  have hInt35 : (2695454015272761679431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2695454015272761679431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27444716825000000000 : Int) * 2695454015272761679431 = (27444716825000000000 : Int) * 2695454015272761679431 := rfl
  have hBridge38 : ((q11EdgeS000G012082P00AtanReduced - ((q11EdgeS000G012082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P00AtanReduced * ((q11EdgeS000G012082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082P00AtanDown_exact : rdn q11EdgeS000G012082P00AtanRatio = q11EdgeS000G012082P00AtanDown := by
  have hBridge1 : q11EdgeS000G012082P00AtanRatio = N3.frac (27444716825000000000) (2695454015272761679431) := rfl
  have hInt2 : 0 < (2695454015272761679431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11195065877 : Int) * 2695454015272761679431 ≤ (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 704393406248799124013 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 < ((11195065877 : Int)+1) * 2695454015272761679431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1991060609023962555417 rfl
  have hBridge5 : (rdn q11EdgeS000G012082P00AtanRatio) = N3.frac (11195065877) 1099511627776 := root129_rdn_cert (11195065877 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P00AtanDown = N3.frac (11195065877) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11195065877 : Int) * 1099511627776 = (11195065877 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082P00AtanRatio) = q11EdgeS000G012082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082P00AtanUp_exact : rup q11EdgeS000G012082P00AtanRatio = q11EdgeS000G012082P00AtanUp := by
  have hBridge1 : q11EdgeS000G012082P00AtanRatio = N3.frac (27444716825000000000) (2695454015272761679431) := rfl
  have hInt2 : 0 < (2695454015272761679431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11195065878 : Int)-1) * 2695454015272761679431 < (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 704393406248799124012 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 ≤ (11195065878 : Int) * 2695454015272761679431 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1991060609023962555418 rfl
  have hBridge5 : (rup q11EdgeS000G012082P00AtanRatio) = N3.frac (11195065878) 1099511627776 := root129_rup_cert (11195065878 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P00AtanUp = N3.frac (5597532939) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11195065878 : Int) * 549755813888 = (5597532939 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082P00AtanRatio) = q11EdgeS000G012082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082P00AtanH0 : Rat := ((8947186650776136465618697502808415509166648211559315830802169413161964914745750549448241403691636144049051324040848046139453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G012082P00AtanH1 : Rat := ((2466911581276191498883708737436741157249561816479045868896935124132092898994568719068964726065799003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G012082P00AtanH2 : Rat := ((1224334354413261784290897942509943962620109897206523747994884142729219854413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G012082P00AtanH3 : Rat := ((144676996502056526968613133700754269580413094214799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G012082P00AtanH4 : Rat := ((13297056050261007593755775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G012082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P00AtanP1 : Rat := ((125329499990369779129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G012082P00AtanP2 : Rat := ((15707483567836098466788752154024243998641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G012082P00AtanP3 : Rat := ((1968611061663847766707536173325701346885946728304290946163689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G012082P00AtanP4 : Rat := ((246725040033841049344655500085709833145193617893518777097711911416898104809846881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G012082P00AtanP5 : Rat := ((30921925902545265163908794878296528263940198409780990421893521419087348971093389361269367080279546649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G012082P00AtanP6 : Rat := ((3875429512105261834161900383095761026678063965184408343658950188193537817562868416119725207570869823836377077346382088721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G012082P00AtanH6_exact : hsum (-q11EdgeS000G012082P00AtanDown ^ 2) 6 0 = q11EdgeS000G012082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G012082P00AtanDown = N3.frac (11195065877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11195065877 : Int) * (11195065877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125329499990369779129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P00AtanDown ^ 2) = (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) := pow_two q11EdgeS000G012082P00AtanDown
  have hBridge8 : (q11EdgeS000G012082P00AtanDown ^ 2) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P00AtanDown ^ 2)) = N3.frac (-125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082P00AtanH5_exact : hsum (-q11EdgeS000G012082P00AtanDown ^ 2) 5 1 = q11EdgeS000G012082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G012082P00AtanDown = N3.frac (11195065877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11195065877 : Int) * (11195065877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125329499990369779129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P00AtanDown ^ 2) = (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) := pow_two q11EdgeS000G012082P00AtanDown
  have hBridge8 : (q11EdgeS000G012082P00AtanDown ^ 2) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P00AtanDown ^ 2)) = N3.frac (-125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-125329499990369779129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH6)) = q11EdgeS000G012082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P00AtanDown ^ 2) 5 0 q11EdgeS000G012082P00AtanH6 q11EdgeS000G012082P00AtanH5 q11EdgeS000G012082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_98a1f367be65c8f1 : q11EdgeS000G012082P00AtanH4 = N3.frac (13297056050261007593755775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P00AtanH4_exact : hsum (-q11EdgeS000G012082P00AtanDown ^ 2) 4 2 = q11EdgeS000G012082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G012082P00AtanDown = N3.frac (11195065877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11195065877 : Int) * (11195065877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125329499990369779129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P00AtanDown ^ 2) = (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) := pow_two q11EdgeS000G012082P00AtanDown
  have hBridge8 : (q11EdgeS000G012082P00AtanDown ^ 2) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P00AtanDown ^ 2)) = N3.frac (-125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P00AtanH4 = N3.frac (13297056050261007593755775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98a1f367be65c8f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-125329499990369779129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-125329499990369779129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH5) = N3.frac (-125329499990369779129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-125329499990369779129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297056050261007593755775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH5)) = N3.frac (13297056050261007593755775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297056050261007593755775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297056050261007593755775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH5)) = q11EdgeS000G012082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P00AtanDown ^ 2) 4 1 q11EdgeS000G012082P00AtanH5 q11EdgeS000G012082P00AtanH4 q11EdgeS000G012082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eb76ee72a13a6aa2 : q11EdgeS000G012082P00AtanH3 = N3.frac (144676996502056526968613133700754269580413094214799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P00AtanH3_exact : hsum (-q11EdgeS000G012082P00AtanDown ^ 2) 3 3 = q11EdgeS000G012082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G012082P00AtanDown = N3.frac (11195065877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11195065877 : Int) * (11195065877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125329499990369779129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P00AtanDown ^ 2) = (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) := pow_two q11EdgeS000G012082P00AtanDown
  have hBridge8 : (q11EdgeS000G012082P00AtanDown ^ 2) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P00AtanDown ^ 2)) = N3.frac (-125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P00AtanH3 = N3.frac (144676996502056526968613133700754269580413094214799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb76ee72a13a6aa2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P00AtanH4 = N3.frac (13297056050261007593755775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98a1f367be65c8f1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-125329499990369779129 : Int) * (13297056050261007593755775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1666513386123133364523534022535623646318219975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH4) = N3.frac (-1666513386123133364523534022535623646318219975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1666513386123133364523534022535623646318219975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144676996502056526968613133700754269580413094214799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH4)) = N3.frac (144676996502056526968613133700754269580413094214799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144676996502056526968613133700754269580413094214799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144676996502056526968613133700754269580413094214799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH4)) = q11EdgeS000G012082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P00AtanDown ^ 2) 3 2 q11EdgeS000G012082P00AtanH4 q11EdgeS000G012082P00AtanH3 q11EdgeS000G012082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_799e3d8fac7449bf : q11EdgeS000G012082P00AtanH2 = N3.frac (1224334354413261784290897942509943962620109897206523747994884142729219854413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P00AtanH2_exact : hsum (-q11EdgeS000G012082P00AtanDown ^ 2) 2 4 = q11EdgeS000G012082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G012082P00AtanDown = N3.frac (11195065877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11195065877 : Int) * (11195065877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125329499990369779129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P00AtanDown ^ 2) = (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) := pow_two q11EdgeS000G012082P00AtanDown
  have hBridge8 : (q11EdgeS000G012082P00AtanDown ^ 2) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P00AtanDown ^ 2)) = N3.frac (-125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P00AtanH2 = N3.frac (1224334354413261784290897942509943962620109897206523747994884142729219854413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_799e3d8fac7449bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P00AtanH3 = N3.frac (144676996502056526968613133700754269580413094214799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb76ee72a13a6aa2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-125329499990369779129 : Int) * (144676996502056526968613133700754269580413094214799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-18132295631711222065445100979713769667288665656037996677790953313130071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH3) = N3.frac (-18132295631711222065445100979713769667288665656037996677790953313130071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-18132295631711222065445100979713769667288665656037996677790953313130071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224334354413261784290897942509943962620109897206523747994884142729219854413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH3)) = N3.frac (1224334354413261784290897942509943962620109897206523747994884142729219854413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224334354413261784290897942509943962620109897206523747994884142729219854413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224334354413261784290897942509943962620109897206523747994884142729219854413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH3)) = q11EdgeS000G012082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P00AtanDown ^ 2) 2 3 q11EdgeS000G012082P00AtanH3 q11EdgeS000G012082P00AtanH2 q11EdgeS000G012082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_860f4335aa994b7b : q11EdgeS000G012082P00AtanH1 = N3.frac (2466911581276191498883708737436741157249561816479045868896935124132092898994568719068964726065799003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P00AtanH1_exact : hsum (-q11EdgeS000G012082P00AtanDown ^ 2) 1 5 = q11EdgeS000G012082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G012082P00AtanDown = N3.frac (11195065877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11195065877 : Int) * (11195065877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125329499990369779129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P00AtanDown ^ 2) = (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) := pow_two q11EdgeS000G012082P00AtanDown
  have hBridge8 : (q11EdgeS000G012082P00AtanDown ^ 2) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P00AtanDown ^ 2)) = N3.frac (-125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P00AtanH1 = N3.frac (2466911581276191498883708737436741157249561816479045868896935124132092898994568719068964726065799003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_860f4335aa994b7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P00AtanH2 = N3.frac (1224334354413261784290897942509943962620109897206523747994884142729219854413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_799e3d8fac7449bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-125329499990369779129 : Int) * (1224334354413261784290897942509943962620109897206523747994884142729219854413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-153445212459646282541333189091535116561906842888080391897932902570884282071116207556484345946277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH2) = N3.frac (-153445212459646282541333189091535116561906842888080391897932902570884282071116207556484345946277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-153445212459646282541333189091535116561906842888080391897932902570884282071116207556484345946277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466911581276191498883708737436741157249561816479045868896935124132092898994568719068964726065799003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH2)) = N3.frac (2466911581276191498883708737436741157249561816479045868896935124132092898994568719068964726065799003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466911581276191498883708737436741157249561816479045868896935124132092898994568719068964726065799003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466911581276191498883708737436741157249561816479045868896935124132092898994568719068964726065799003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH2)) = q11EdgeS000G012082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P00AtanDown ^ 2) 1 4 q11EdgeS000G012082P00AtanH2 q11EdgeS000G012082P00AtanH1 q11EdgeS000G012082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_97fe261be182cf75 : q11EdgeS000G012082P00AtanH0 = N3.frac (8947186650776136465618697502808415509166648211559315830802169413161964914745750549448241403691636144049051324040848046139453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P00AtanH0_exact : hsum (-q11EdgeS000G012082P00AtanDown ^ 2) 0 6 = q11EdgeS000G012082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G012082P00AtanDown = N3.frac (11195065877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11195065877 : Int) * (11195065877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125329499990369779129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P00AtanDown ^ 2) = (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) := pow_two q11EdgeS000G012082P00AtanDown
  have hBridge8 : (q11EdgeS000G012082P00AtanDown ^ 2) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P00AtanDown ^ 2)) = N3.frac (-125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P00AtanH0 = N3.frac (8947186650776136465618697502808415509166648211559315830802169413161964914745750549448241403691636144049051324040848046139453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_97fe261be182cf75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P00AtanH1 = N3.frac (2466911581276191498883708737436741157249561816479045868896935124132092898994568719068964726065799003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_860f4335aa994b7b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-125329499990369779129 : Int) * (2466911581276191498883708737436741157249561816479045868896935124132092898994568719068964726065799003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-309176795001797539062428182020635385782360593943641156065257251379095542604189943479745424041441876353166844722018408387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH1) = N3.frac (-309176795001797539062428182020635385782360593943641156065257251379095542604189943479745424041441876353166844722018408387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-309176795001797539062428182020635385782360593943641156065257251379095542604189943479745424041441876353166844722018408387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947186650776136465618697502808415509166648211559315830802169413161964914745750549448241403691636144049051324040848046139453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH1)) = N3.frac (8947186650776136465618697502808415509166648211559315830802169413161964914745750549448241403691636144049051324040848046139453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947186650776136465618697502808415509166648211559315830802169413161964914745750549448241403691636144049051324040848046139453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947186650776136465618697502808415509166648211559315830802169413161964914745750549448241403691636144049051324040848046139453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P00AtanDown ^ 2)) * q11EdgeS000G012082P00AtanH1)) = q11EdgeS000G012082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P00AtanDown ^ 2) 0 5 q11EdgeS000G012082P00AtanH1 q11EdgeS000G012082P00AtanH0 q11EdgeS000G012082P00AtanH1_exact hBridge33
theorem q11EdgeS000G012082P00AtanP0_exact : (q11EdgeS000G012082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G012082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_09bbafe1e5d5642e : q11EdgeS000G012082P00AtanP1 = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P00AtanP1_exact : (q11EdgeS000G012082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G012082P00AtanP1 = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09bbafe1e5d5642e
  have hBridge2 : q11EdgeS000G012082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P00AtanDown = N3.frac (11195065877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11195065877 : Int) * (11195065877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125329499990369779129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P00AtanDown ^ 2) = (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) := pow_two q11EdgeS000G012082P00AtanDown
  have hBridge10 : (q11EdgeS000G012082P00AtanDown ^ 2) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (125329499990369779129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125329499990369779129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P00AtanP0 * (q11EdgeS000G012082P00AtanDown ^ 2)) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125329499990369779129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (125329499990369779129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P00AtanP0 * (q11EdgeS000G012082P00AtanDown ^ 2)) = q11EdgeS000G012082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P00AtanDown ^ 2) 0 q11EdgeS000G012082P00AtanP0 q11EdgeS000G012082P00AtanP1 q11EdgeS000G012082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_66c36d747b02f638 : q11EdgeS000G012082P00AtanP2 = N3.frac (15707483567836098466788752154024243998641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P00AtanP2_exact : (q11EdgeS000G012082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G012082P00AtanP2 = N3.frac (15707483567836098466788752154024243998641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_66c36d747b02f638
  have hBridge2 : q11EdgeS000G012082P00AtanP1 = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09bbafe1e5d5642e
  have hBridge3 : q11EdgeS000G012082P00AtanDown = N3.frac (11195065877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11195065877 : Int) * (11195065877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125329499990369779129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P00AtanDown ^ 2) = (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) := pow_two q11EdgeS000G012082P00AtanDown
  have hBridge10 : (q11EdgeS000G012082P00AtanDown ^ 2) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125329499990369779129 : Int) * (125329499990369779129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15707483567836098466788752154024243998641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P00AtanP1 * (q11EdgeS000G012082P00AtanDown ^ 2)) = N3.frac (15707483567836098466788752154024243998641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15707483567836098466788752154024243998641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15707483567836098466788752154024243998641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P00AtanP1 * (q11EdgeS000G012082P00AtanDown ^ 2)) = q11EdgeS000G012082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P00AtanDown ^ 2) 1 q11EdgeS000G012082P00AtanP1 q11EdgeS000G012082P00AtanP2 q11EdgeS000G012082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_24d95ab31888a9fe : q11EdgeS000G012082P00AtanP3 = N3.frac (1968611061663847766707536173325701346885946728304290946163689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P00AtanP3_exact : (q11EdgeS000G012082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G012082P00AtanP3 = N3.frac (1968611061663847766707536173325701346885946728304290946163689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24d95ab31888a9fe
  have hBridge2 : q11EdgeS000G012082P00AtanP2 = N3.frac (15707483567836098466788752154024243998641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_66c36d747b02f638
  have hBridge3 : q11EdgeS000G012082P00AtanDown = N3.frac (11195065877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11195065877 : Int) * (11195065877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125329499990369779129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P00AtanDown ^ 2) = (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) := pow_two q11EdgeS000G012082P00AtanDown
  have hBridge10 : (q11EdgeS000G012082P00AtanDown ^ 2) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15707483567836098466788752154024243998641 : Int) * (125329499990369779129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1968611061663847766707536173325701346885946728304290946163689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P00AtanP2 * (q11EdgeS000G012082P00AtanDown ^ 2)) = N3.frac (1968611061663847766707536173325701346885946728304290946163689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1968611061663847766707536173325701346885946728304290946163689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1968611061663847766707536173325701346885946728304290946163689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P00AtanP2 * (q11EdgeS000G012082P00AtanDown ^ 2)) = q11EdgeS000G012082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P00AtanDown ^ 2) 2 q11EdgeS000G012082P00AtanP2 q11EdgeS000G012082P00AtanP3 q11EdgeS000G012082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_06b9fa2b66b601a6 : q11EdgeS000G012082P00AtanP4 = N3.frac (246725040033841049344655500085709833145193617893518777097711911416898104809846881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P00AtanP4_exact : (q11EdgeS000G012082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G012082P00AtanP4 = N3.frac (246725040033841049344655500085709833145193617893518777097711911416898104809846881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06b9fa2b66b601a6
  have hBridge2 : q11EdgeS000G012082P00AtanP3 = N3.frac (1968611061663847766707536173325701346885946728304290946163689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24d95ab31888a9fe
  have hBridge3 : q11EdgeS000G012082P00AtanDown = N3.frac (11195065877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11195065877 : Int) * (11195065877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125329499990369779129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P00AtanDown ^ 2) = (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) := pow_two q11EdgeS000G012082P00AtanDown
  have hBridge10 : (q11EdgeS000G012082P00AtanDown ^ 2) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1968611061663847766707536173325701346885946728304290946163689 : Int) * (125329499990369779129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (246725040033841049344655500085709833145193617893518777097711911416898104809846881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P00AtanP3 * (q11EdgeS000G012082P00AtanDown ^ 2)) = N3.frac (246725040033841049344655500085709833145193617893518777097711911416898104809846881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246725040033841049344655500085709833145193617893518777097711911416898104809846881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (246725040033841049344655500085709833145193617893518777097711911416898104809846881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P00AtanP3 * (q11EdgeS000G012082P00AtanDown ^ 2)) = q11EdgeS000G012082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P00AtanDown ^ 2) 3 q11EdgeS000G012082P00AtanP3 q11EdgeS000G012082P00AtanP4 q11EdgeS000G012082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2430d0c1dde2916b : q11EdgeS000G012082P00AtanP5 = N3.frac (30921925902545265163908794878296528263940198409780990421893521419087348971093389361269367080279546649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P00AtanP5_exact : (q11EdgeS000G012082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G012082P00AtanP5 = N3.frac (30921925902545265163908794878296528263940198409780990421893521419087348971093389361269367080279546649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2430d0c1dde2916b
  have hBridge2 : q11EdgeS000G012082P00AtanP4 = N3.frac (246725040033841049344655500085709833145193617893518777097711911416898104809846881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06b9fa2b66b601a6
  have hBridge3 : q11EdgeS000G012082P00AtanDown = N3.frac (11195065877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11195065877 : Int) * (11195065877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125329499990369779129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P00AtanDown ^ 2) = (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) := pow_two q11EdgeS000G012082P00AtanDown
  have hBridge10 : (q11EdgeS000G012082P00AtanDown ^ 2) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (246725040033841049344655500085709833145193617893518777097711911416898104809846881 : Int) * (125329499990369779129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (30921925902545265163908794878296528263940198409780990421893521419087348971093389361269367080279546649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P00AtanP4 * (q11EdgeS000G012082P00AtanDown ^ 2)) = N3.frac (30921925902545265163908794878296528263940198409780990421893521419087348971093389361269367080279546649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30921925902545265163908794878296528263940198409780990421893521419087348971093389361269367080279546649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (30921925902545265163908794878296528263940198409780990421893521419087348971093389361269367080279546649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P00AtanP4 * (q11EdgeS000G012082P00AtanDown ^ 2)) = q11EdgeS000G012082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P00AtanDown ^ 2) 4 q11EdgeS000G012082P00AtanP4 q11EdgeS000G012082P00AtanP5 q11EdgeS000G012082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9bbae0edabf68665 : q11EdgeS000G012082P00AtanP6 = N3.frac (3875429512105261834161900383095761026678063965184408343658950188193537817562868416119725207570869823836377077346382088721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P00AtanP6_exact : (q11EdgeS000G012082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G012082P00AtanP6 = N3.frac (3875429512105261834161900383095761026678063965184408343658950188193537817562868416119725207570869823836377077346382088721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9bbae0edabf68665
  have hBridge2 : q11EdgeS000G012082P00AtanP5 = N3.frac (30921925902545265163908794878296528263940198409780990421893521419087348971093389361269367080279546649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2430d0c1dde2916b
  have hBridge3 : q11EdgeS000G012082P00AtanDown = N3.frac (11195065877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11195065877 : Int) * (11195065877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125329499990369779129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P00AtanDown ^ 2) = (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanDown) := pow_two q11EdgeS000G012082P00AtanDown
  have hBridge10 : (q11EdgeS000G012082P00AtanDown ^ 2) = N3.frac (125329499990369779129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30921925902545265163908794878296528263940198409780990421893521419087348971093389361269367080279546649 : Int) * (125329499990369779129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3875429512105261834161900383095761026678063965184408343658950188193537817562868416119725207570869823836377077346382088721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P00AtanP5 * (q11EdgeS000G012082P00AtanDown ^ 2)) = N3.frac (3875429512105261834161900383095761026678063965184408343658950188193537817562868416119725207570869823836377077346382088721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3875429512105261834161900383095761026678063965184408343658950188193537817562868416119725207570869823836377077346382088721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3875429512105261834161900383095761026678063965184408343658950188193537817562868416119725207570869823836377077346382088721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P00AtanP5 * (q11EdgeS000G012082P00AtanDown ^ 2)) = q11EdgeS000G012082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P00AtanDown ^ 2) 5 q11EdgeS000G012082P00AtanP5 q11EdgeS000G012082P00AtanP6 q11EdgeS000G012082P00AtanP5_exact hBridge19
def q11EdgeS000G012082P00AtanSeries : QI := ⟨((1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523 : Rat) / (45045 * 2 ^ 520)), ((1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G012082P00AtanShifted : QI := ⟨((1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523 : Rat) / (45045 * 2 ^ 520)), ((1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G012082P00AtanPositive : QI := ⟨((4602249372888599915014704830833786485230344321120195240543298194461144491790001272096711608493630552572455767187992014795604523465296207174115688398942309521860798491106936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4602249372891282012720966393128305241205779054682453454193760734658148752688641139874504695233970555380082204006070653085741151287972074331767565390925797368541887754277812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G012082P00AtanValue : QI := ⟨((1715914147141 : Rat) / 1099511627776), ((1715914147143 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e44eb4ccccc2af6f : q11EdgeS000G012082P00AtanSeries.lo = N3.frac (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b9d45e208c3c133 : q11EdgeS000G012082P00AtanSeries.hi = N3.frac (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P00AtanSeries_exact : atser q11EdgeS000G012082P00AtanRatio = q11EdgeS000G012082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082P00AtanRatio q11EdgeS000G012082P00AtanDown q11EdgeS000G012082P00AtanUp q11EdgeS000G012082P00AtanH0 q11EdgeS000G012082P00AtanP6 q11EdgeS000G012082P00AtanSeries
    q11EdgeS000G012082P00AtanDown_exact q11EdgeS000G012082P00AtanUp_exact q11EdgeS000G012082P00AtanH0_exact q11EdgeS000G012082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P00AtanDown = N3.frac (11195065877) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082P00AtanUp = N3.frac (5597532939) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G012082P00AtanH0 = N3.frac (8947186650776136465618697502808415509166648211559315830802169413161964914745750549448241403691636144049051324040848046139453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_97fe261be182cf75
  have hBridge7 : q11EdgeS000G012082P00AtanP6 = N3.frac (3875429512105261834161900383095761026678063965184408343658950188193537817562868416119725207570869823836377077346382088721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9bbae0edabf68665
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11195065877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11195065877 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11195065877 : Int) * (8947186650776136465618697502808415509166648211559315830802169413161964914745750549448241403691636144049051324040848046139453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (100164343969253840912143264106875604135109124099690773618879272334862628091341366106882008516126817626543391091991367715477911863745281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanH0) = N3.frac (100164343969253840912143264106875604135109124099690773618879272334862628091341366106882008516126817626543391091991367715477911863745281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11195065877 : Int) * (3875429512105261834161900383095761026678063965184408343658950188193537817562868416119725207570869823836377077346382088721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (43385688689688375191776323872268581893110080561059285860530402577488203493307119507542972417893386824039626249905471830844453673317 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanP6) = N3.frac (43385688689688375191776323872268581893110080561059285860530402577488203493307119507542972417893386824039626249905471830844453673317) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (43385688689688375191776323872268581893110080561059285860530402577488203493307119507542972417893386824039626249905471830844453673317 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (43385688689688375191776323872268581893110080561059285860530402577488203493307119507542972417893386824039626249905471830844453673317 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanP6) / (13 : Rat)) = N3.frac (43385688689688375191776323872268581893110080561059285860530402577488203493307119507542972417893386824039626249905471830844453673317) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((100164343969253840912143264106875604135109124099690773618879272334862628091341366106882008516126817626543391091991367715477911863745281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (43385688689688375191776323872268581893110080561059285860530402577488203493307119507542972417893386824039626249905471830844453673317 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanH0) - ((q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanP6) / (13 : Rat))) = N3.frac (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((100164343969253840912143264106875604135109124099690773618879272334862628091341366106882008516126817626543391091991367715477911863745281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (43385688689688375191776323872268581893110080561059285860530402577488203493307119507542972417893386824039626249905471830844453673317 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1574186401179493900661415014444871599671659903625900392904576406475758994257833636378005980404394091601672472388557913814850897113393175981242303320393038264333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanH0) + ((q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanP6) / (13 : Rat))) = N3.frac (1574186401179493900661415014444871599671659903625900392904576406475758994257833636378005980404394091601672472388557913814850897113393175981242303320393038264333) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5597532939 : Int) * 1099511627776 - (11195065877 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G012082P00AtanUp - q11EdgeS000G012082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1574186401179493900661415014444871599671659903625900392904576406475758994257833636378005980404394091601672472388557913814850897113393175981242303320393038264333 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanH0) + ((q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P00AtanUp - q11EdgeS000G012082P00AtanDown)) = N3.frac (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082P00AtanSeries.lo = N3.frac (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e44eb4ccccc2af6f
  have hBridge52 : q11EdgeS000G012082P00AtanSeries.hi = N3.frac (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b9d45e208c3c133
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanH0) - ((q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanP6) / (13 : Rat))) = q11EdgeS000G012082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanH0) + ((q11EdgeS000G012082P00AtanDown * q11EdgeS000G012082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P00AtanUp - q11EdgeS000G012082P00AtanDown)) = q11EdgeS000G012082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7788d56b8c78fcd9 : q11EdgeS000G012082P00AtanShifted.lo = N3.frac (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f9c05c39ba8e085 : q11EdgeS000G012082P00AtanShifted.hi = N3.frac (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P00AtanShifted_exact : atanS q11EdgeS000G012082P00AtanReduced = q11EdgeS000G012082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082P00AtanReduced q11EdgeS000G012082P00AtanRatio q11EdgeS000G012082P00AtanIndex q11EdgeS000G012082P00AtanSeries q11EdgeS000G012082P00AtanShifted
    q11EdgeS000G012082P00AtanIndex_exact q11EdgeS000G012082P00AtanRatio_exact q11EdgeS000G012082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P00AtanSeries.lo = N3.frac (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e44eb4ccccc2af6f
  have hBridge5 : q11EdgeS000G012082P00AtanSeries.hi = N3.frac (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b9d45e208c3c133
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082P00AtanSeries.lo) = N3.frac (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082P00AtanSeries.hi) = N3.frac (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082P00AtanShifted.lo = N3.frac (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7788d56b8c78fcd9
  have hBridge17 : q11EdgeS000G012082P00AtanShifted.hi = N3.frac (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f9c05c39ba8e085
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082P00AtanSeries.lo) = q11EdgeS000G012082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082P00AtanSeries.hi) = q11EdgeS000G012082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ef1a305576d17bd3 : q11EdgeS000G012082P00AtanPositive.lo = N3.frac (4602249372888599915014704830833786485230344321120195240543298194461144491790001272096711608493630552572455767187992014795604523465296207174115688398942309521860798491106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b83ee3766777b5b : q11EdgeS000G012082P00AtanPositive.hi = N3.frac (4602249372891282012720966393128305241205779054682453454193760734658148752688641139874504695233970555380082204006070653085741151287972074331767565390925797368541887754277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P00AtanPositive_exact : atanP q11EdgeS000G012082P00AtanMagnitude = q11EdgeS000G012082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082P00AtanMagnitude q11EdgeS000G012082P00AtanReduced q11EdgeS000G012082P00AtanShifted q11EdgeS000G012082P00AtanPositive
    q11EdgeS000G012082P00AtanReduced_exact q11EdgeS000G012082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P00AtanMagnitude = N3.frac (2695454015272761679431) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (1 : Int) * 27444716825000000000 < (2695454015272761679431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2668009298447761679430 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082P00AtanShifted.lo = N3.frac (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7788d56b8c78fcd9
  have hBridge24 : q11EdgeS000G012082P00AtanShifted.hi = N3.frac (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f9c05c39ba8e085
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1574186401320113064110398884507455646887693079868345996240920031966209719504158506353142322762713280014167468229452317927214658441718630045715844132014879242253 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4602249372888599915014704830833786485230344321120195240543298194461144491790001272096711608493630552572455767187992014795604523465296207174115688398942309521860798491106936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P00AtanShifted.hi) = N3.frac (4602249372888599915014704830833786485230344321120195240543298194461144491790001272096711608493630552572455767187992014795604523465296207174115688398942309521860798491106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1574186401179493900661414713782048980131219824615975958083303887222900706116982622902316118411143882983334285115759057813680206518783264136322515568329082177523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4602249372891282012720966393128305241205779054682453454193760734658148752688641139874504695233970555380082204006070653085741151287972074331767565390925797368541887754277812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P00AtanShifted.lo) = N3.frac (4602249372891282012720966393128305241205779054682453454193760734658148752688641139874504695233970555380082204006070653085741151287972074331767565390925797368541887754277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082P00AtanPositive.lo = N3.frac (4602249372888599915014704830833786485230344321120195240543298194461144491790001272096711608493630552572455767187992014795604523465296207174115688398942309521860798491106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef1a305576d17bd3
  have hBridge46 : q11EdgeS000G012082P00AtanPositive.hi = N3.frac (4602249372891282012720966393128305241205779054682453454193760734658148752688641139874504695233970555380082204006070653085741151287972074331767565390925797368541887754277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b83ee3766777b5b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4602249372888599915014704830833786485230344321120195240543298194461144491790001272096711608493630552572455767187992014795604523465296207174115688398942309521860798491106936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4602249372888599915014704830833786485230344321120195240543298194461144491790001272096711608493630552572455767187992014795604523465296207174115688398942309521860798491106936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P00AtanShifted.hi) = q11EdgeS000G012082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4602249372891282012720966393128305241205779054682453454193760734658148752688641139874504695233970555380082204006070653085741151287972074331767565390925797368541887754277812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4602249372891282012720966393128305241205779054682453454193760734658148752688641139874504695233970555380082204006070653085741151287972074331767565390925797368541887754277812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P00AtanShifted.lo) = q11EdgeS000G012082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082P00AtanValue_exact : atanI q11EdgeS000G012082P00AtanArgument = q11EdgeS000G012082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082P00AtanArgument q11EdgeS000G012082P00AtanMagnitude q11EdgeS000G012082P00AtanPositive q11EdgeS000G012082P00AtanValue
    q11EdgeS000G012082P00AtanMagnitude_exact q11EdgeS000G012082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P00AtanArgument = N3.frac (2695454015272761679431) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (0 : Int) * 27444716825000000000 ≤ (2695454015272761679431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695454015272761679431 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P00AtanPositive.lo = N3.frac (4602249372888599915014704830833786485230344321120195240543298194461144491790001272096711608493630552572455767187992014795604523465296207174115688398942309521860798491106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef1a305576d17bd3
  have hBridge10 : q11EdgeS000G012082P00AtanPositive.hi = N3.frac (4602249372891282012720966393128305241205779054682453454193760734658148752688641139874504695233970555380082204006070653085741151287972074331767565390925797368541887754277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b83ee3766777b5b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1715914147141 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4602249372888599915014704830833786485230344321120195240543298194461144491790001272096711608493630552572455767187992014795604523465296207174115688398942309521860798491106936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1211939166743197625599276008127297752750849778260290086518043142380824486941520419812110886808696675677851448872096615830839157183813282316562629038239791040112748749737951232 rfl
  have hInt13 : (4602249372888599915014704830833786485230344321120195240543298194461144491790001272096711608493630552572455767187992014795604523465296207174115688398942309521860798491106936807 : Int) * 1099511627776 < ((1715914147141 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1737058431910436585095606589744686323481123041019906982327454051136982450239450886682227139367710379499382364858422252141364669238374868285181041467029047359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G012082P00AtanPositive.lo) = N3.frac (1715914147141) 1099511627776 := root129_rdn_cert (1715914147141 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1715914147143 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4602249372891282012720966393128305241205779054682453454193760734658148752688641139874504695233970555380082204006070653085741151287972074331767565390925797368541887754277812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1211939182955489680971536315368084244806264488226143684992532568334327114531237780108571191334043353277079206303222770608468713303778817112306183751208527545878453218101428223 rfl
  have hInt17 : (4602249372891282012720966393128305241205779054682453454193760734658148752688641139874504695233970555380082204006070653085741151287972074331767565390925797368541887754277812249 : Int) * 1099511627776 ≤ (1715914147143 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1737058415698144529723346282503899831425708331054053383852964625183479822649733526385766834842363701900154607427296097363735113118409333489437486754060310854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G012082P00AtanPositive.hi) = N3.frac (1715914147143) 1099511627776 := root129_rup_cert (1715914147143 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082P00AtanValue.lo = N3.frac (1715914147141) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G012082P00AtanValue.hi = N3.frac (1715914147143) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715914147141 : Int) * 1099511627776 = (1715914147141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082P00AtanPositive.lo) = q11EdgeS000G012082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715914147143 : Int) * 1099511627776 = (1715914147143 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082P00AtanPositive.hi) = q11EdgeS000G012082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082P00 : EV := ⟨⟨((-511430221423 : Rat) / 1099511627776), ((-127857555355 : Rat) / 274877906944)⟩, ⟨((844846062599 : Rat) / 1099511627776), ((105605757825 : Rat) / 137438953472)⟩, ⟨((1715914147141 : Rat) / 1099511627776), ((1715914147143 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G012082P00AtU_exact : edge q11EdgeS000G012082P00U q11EdgeS000G012082Y = q11EdgeS000G012082P00 := by
  refine q11Edge082_exact q11EdgeS000G012082P00U q11EdgeS000G012082Y q11EdgeS000G012082P00LogArgument q11EdgeS000G012082P00AtanArgument q11EdgeS000G012082P00LogValue q11EdgeS000G012082P00AtanValue q11EdgeS000G012082P00
    q11EdgeS000G012082P00LogArgument_exact q11EdgeS000G012082P00AtanArgument_exact q11EdgeS000G012082P00LogValue_exact q11EdgeS000G012082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P00U = N3.frac (2695454015272761679431) (1250114904365912845000) := rfl
  have hBridge5 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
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
  have hInt17 : 0 < (1250114904365912845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250114904365912844999 rfl
  have hInt18 : (0 : Int) * 1250114904365912845000 ≤ (2695454015272761679431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695454015272761679431 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082P00LogValue.lo = N3.frac (844846062599) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G012082P00LogValue.hi = N3.frac (105605757825) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844846062599 : Int) * (1099511627776 : Int) = (844846062599 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P00LogValue.lo) = N3.frac (844846062599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (105605757825 : Int) * (137438953472 : Int) = (105605757825 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P00LogValue.hi) = N3.frac (105605757825) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082P00AtanValue.lo = N3.frac (1715914147141) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G012082P00AtanValue.hi = N3.frac (1715914147143) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844846062599 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254665565177 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P00LogValue.lo) - (1 : Rat)) = N3.frac (-254665565177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (47397099082979427632210247680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2695454015272761679431 : Int) * (-254665565177 : Int) * (47397099082979427632210247680000 : Int) = (-23670321386484546307100803819803 : Int) * 1250114904365912845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P00LogValue.lo) - (1 : Rat))) = N3.frac (-23670321386484546307100803819803) (47397099082979427632210247680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (1715914147141 : Int) * (4295362104395010629169053696 : Int) = (147164930825925401085390625 : Int) * 250022980873182569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082P00AtanValue.lo) = N3.frac (147164930825925401085390625) (4295362104395010629169053696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (47397099082979427632210247680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374515873406403401334097182720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-23670321386484546307100803819803 : Int) * 4295362104395010629169053696 + (147164930825925401085390625 : Int) * 47397099082979427632210247680000) * (1374515873406403401334097182720000 : Int) = (-639346542343755714558598310774287 : Int) * 47397099082979427632210247680000 * 4295362104395010629169053696 := rfl
  have hBridge57 : ((q11EdgeS000G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P00AtanValue.lo)) = N3.frac (-639346542343755714558598310774287) (1374515873406403401334097182720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((105605757825 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-31833195647 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P00LogValue.hi) - (1 : Rat)) = N3.frac (-31833195647) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171814484175800425166762147840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2695454015272761679431 : Int) * (-31833195647 : Int) * (171814484175800425166762147840000 : Int) = (-85804915025669548611331318636857 : Int) * 1250114904365912845000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P00LogValue.hi) - (1 : Rat))) = N3.frac (-85804915025669548611331318636857) (171814484175800425166762147840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (1715914147143 : Int) * (4295362104395010629169053696 : Int) = (147164930826096930565546875 : Int) * 250022980873182569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082P00AtanValue.hi) = N3.frac (147164930826096930565546875) (4295362104395010629169053696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171814484175800425166762147840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171814484175800425166762147840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-85804915025669548611331318636857 : Int) * 4295362104395010629169053696 + (147164930826096930565546875 : Int) * 171814484175800425166762147840000) * (171814484175800425166762147840000 : Int) = (-79918317792625671388709443636857 : Int) * 171814484175800425166762147840000 * 4295362104395010629169053696 := rfl
  have hBridge77 : ((q11EdgeS000G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P00AtanValue.hi)) = N3.frac (-79918317792625671388709443636857) (171814484175800425166762147840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374515873406403401334097182720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-511430221423 : Int) * 1374515873406403401334097182720000 ≤ (-639346542343755714558598310774287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 324972946731205741929871114764288 rfl
  have hInt80 : (-639346542343755714558598310774287 : Int) * 1099511627776 < ((-511430221423 : Int)+1) * 1374515873406403401334097182720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049542926675197659404226067955711 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P00AtanValue.lo))) = N3.frac (-511430221423) 1099511627776 := root129_rdn_cert (-511430221423 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171814484175800425166762147840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-511430221420 : Int)-1) * 171814484175800425166762147840000 < (-79918317792625671388709443636857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74996975298315318388771382099967 rfl
  have hInt84 : (-79918317792625671388709443636857 : Int) * 1099511627776 ≤ (-511430221420 : Int) * 171814484175800425166762147840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96817508877485106777990765740032 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P00AtanValue.hi))) = N3.frac (-511430221420) 1099511627776 := root129_rup_cert (-511430221420 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082P00.g.lo = N3.frac (-511430221423) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-511430221423 : Int) * 1099511627776 = (-511430221423 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P00AtanValue.lo))) = q11EdgeS000G012082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082P00.g.hi = N3.frac (-127857555355) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-511430221420 : Int) * 274877906944 = (-127857555355 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P00AtanValue.hi))) = q11EdgeS000G012082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082P00.l.lo = N3.frac (844846062599) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844846062599 : Int) * 1099511627776 = (844846062599 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P00LogValue.lo) = q11EdgeS000G012082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082P00.l.hi = N3.frac (105605757825) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (105605757825 : Int) * 137438953472 = (105605757825 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P00LogValue.hi) = q11EdgeS000G012082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082P00.a.lo = N3.frac (1715914147141) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1715914147141 : Int) * 1099511627776 = (1715914147141 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G012082P00AtanValue.lo = q11EdgeS000G012082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082P00.a.hi = N3.frac (1715914147143) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1715914147143 : Int) * 1099511627776 = (1715914147143 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G012082P00AtanValue.hi = q11EdgeS000G012082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082P00_exact : edge (q11EdgeS000G012082X - pinnedEdge 0) q11EdgeS000G012082Y = q11EdgeS000G012082P00 := by
  rw [q11EdgeS000G012082P00U_exact]
  exact q11EdgeS000G012082P00AtU_exact

end Li2Lean.P0.Q11Data
end
