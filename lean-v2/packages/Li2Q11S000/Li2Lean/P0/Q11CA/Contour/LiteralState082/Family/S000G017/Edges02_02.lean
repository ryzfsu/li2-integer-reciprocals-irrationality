/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G017.Coordinates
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
def q11EdgeS000G017082P02U : Rat := ((2382853558189905834989 : Rat) / 1250225225792208805000)
def q11EdgeS000G017082P02LogArgument : Rat := ((5679467462999447696088688307886869296630121 : Rat) / 1563063115207179488583807040719528025000000)
def q11EdgeS000G017082P02AtanArgument : Rat := ((2382853558189905834989 : Rat) / 38423732525000000000)
theorem q11EdgeS000G017082P02U_exact : q11EdgeS000G017082X - pinnedEdge 2 = q11EdgeS000G017082P02U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007966171086010237489 : Int) * 32 - (16 : Int) * 1250225225792208805000) * (1250225225792208805000 : Int) = (2382853558189905834989 : Int) * 1250225225792208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G017082X - pinnedEdge 2) = N3.frac (2382853558189905834989) (1250225225792208805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G017082P02U = N3.frac (2382853558189905834989) (1250225225792208805000) := rfl
  have hInt9 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2382853558189905834989 : Int) * 1250225225792208805000 = (2382853558189905834989 : Int) * 1250225225792208805000 := rfl
  have hBridge12 : (q11EdgeS000G017082X - pinnedEdge 2) = q11EdgeS000G017082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G017082P02LogArgument_exact : q11EdgeS000G017082P02U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082P02LogArgument := by
  have hBridge1 : q11EdgeS000G017082P02U = N3.frac (2382853558189905834989) (1250225225792208805000) := rfl
  have hInt2 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382853558189905834989 : Int) * (2382853558189905834989 : Int) * (1563063115207179488583807040719528025000000 : Int) = (5677991079778294953213063307886869296630121 : Int) * 1250225225792208805000 * 1250225225792208805000 := rfl
  have hBridge6 : (q11EdgeS000G017082P02U * q11EdgeS000G017082P02U) = N3.frac (5677991079778294953213063307886869296630121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P02U ^ 2) = (q11EdgeS000G017082P02U * q11EdgeS000G017082P02U) := pow_two q11EdgeS000G017082P02U
  have hBridge8 : (q11EdgeS000G017082P02U ^ 2) = N3.frac (5677991079778294953213063307886869296630121) (1563063115207179488583807040719528025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt10 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7684746505000000 : Int) * (7684746505000000 : Int) * (62522524608287179543352281628781121 : Int) = (59055328846109715025000000000000 : Int) * 250045045158441761 * 250045045158441761 := rfl
  have hBridge14 : (q11EdgeS000G017082Y * q11EdgeS000G017082Y) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G017082Y ^ 2) = (q11EdgeS000G017082Y * q11EdgeS000G017082Y) := pow_two q11EdgeS000G017082Y
  have hBridge16 : (q11EdgeS000G017082Y ^ 2) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := hBridge15.trans hBridge14
  have hInt17 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5677991079778294953213063307886869296630121 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 1563063115207179488583807040719528025000000) * (1563063115207179488583807040719528025000000 : Int) = (5679467462999447696088688307886869296630121 : Int) * 1563063115207179488583807040719528025000000 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082P02U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (5679467462999447696088688307886869296630121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082P02LogArgument = N3.frac (5679467462999447696088688307886869296630121) (1563063115207179488583807040719528025000000) := rfl
  have hInt23 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5679467462999447696088688307886869296630121 : Int) * 1563063115207179488583807040719528025000000 = (5679467462999447696088688307886869296630121 : Int) * 1563063115207179488583807040719528025000000 := rfl
  have hBridge26 : ((q11EdgeS000G017082P02U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082P02AtanArgument_exact : q11EdgeS000G017082P02U / q11EdgeS000G017082Y = q11EdgeS000G017082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G017082P02U = N3.frac (2382853558189905834989) (1250225225792208805000) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2382853558189905834989 : Int) * 250045045158441761 * (38423732525000000000 : Int) = (2382853558189905834989 : Int) * 1250225225792208805000 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082P02U / q11EdgeS000G017082Y) = N3.frac (2382853558189905834989) (38423732525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082P02AtanArgument = N3.frac (2382853558189905834989) (38423732525000000000) := rfl
  have hInt10 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2382853558189905834989 : Int) * 38423732525000000000 = (2382853558189905834989 : Int) * 38423732525000000000 := rfl
  have hBridge13 : (q11EdgeS000G017082P02U / q11EdgeS000G017082Y) = q11EdgeS000G017082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082P02LogK : Int := 2
def q11EdgeS000G017082P02LogDown : Rat := ((998782527459 : Rat) / 1099511627776)
def q11EdgeS000G017082P02LogUp : Rat := ((249695631865 : Rat) / 274877906944)
def q11EdgeS000G017082P02LogY : Rat := ((-100729100317 : Rat) / 2098294155235)
theorem q11EdgeS000G017082P02LogK_exact : logRed q11EdgeS000G017082P02LogArgument = q11EdgeS000G017082P02LogK := by
  have hBridge1 : q11EdgeS000G017082P02LogArgument = N3.frac (5679467462999447696088688307886869296630121) (1563063115207179488583807040719528025000000) := rfl
  have hInt2 : (1563063115207179488583807040719528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-480447506434544997647182180823734284983719 : Int) * 5679467462999447696088688307886869296630121 + (1745729877396880852827904559407967552961762 : Int) * 1563063115207179488583807040719528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082P02LogArgument.num = (5679467462999447696088688307886869296630121 : Int) ∧ q11EdgeS000G017082P02LogArgument.den = (1563063115207179488583807040719528025000000 : Nat) := N3.canonical hInt2 (-480447506434544997647182180823734284983719) (1745729877396880852827904559407967552961762) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5679467462999447696088688307886869296630121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5679467462999447696088688307886869296630121 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5679467462999447696088688307886869296630121 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563063115207179488583807040719528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563063115207179488583807040719528025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563063115207179488583807040719528025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6252252460828717954335228162878112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5679467462999447696088688307886869296630121 : Int) * 1 * (6252252460828717954335228162878112100000000 : Int) = (5679467462999447696088688307886869296630121 : Int) * 1563063115207179488583807040719528025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G017082P02LogArgument / pow2z (2 : Int)) = N3.frac (5679467462999447696088688307886869296630121) (6252252460828717954335228162878112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6252252460828717954335228162878112100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6252252460828717954335228162878112099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5679467462999447696088688307886869296630121 : Int) * 3 ≤ (4 : Int) * 6252252460828717954335228162878112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7970607454316528729074847727851840510109637 rfl
  have hBridge42 : (q11EdgeS000G017082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6252252460828717954335228162878112100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6252252460828717954335228162878112099999999 rfl
  have hInt45 : (2 : Int) * 6252252460828717954335228162878112100000000 ≤ (5679467462999447696088688307886869296630121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4533897467340907179595608597904383689890363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G017082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G017082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5679467462999447696088688307886869296630121 : Int) - (Nat.log2 1563063115207179488583807040719528025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G017082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G017082P02LogDown_exact : rdn (q11EdgeS000G017082P02LogArgument / pow2z q11EdgeS000G017082P02LogK) = q11EdgeS000G017082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G017082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P02LogArgument = N3.frac (5679467462999447696088688307886869296630121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6252252460828717954335228162878112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5679467462999447696088688307886869296630121 : Int) * 1 * (6252252460828717954335228162878112100000000 : Int) = (5679467462999447696088688307886869296630121 : Int) * 1563063115207179488583807040719528025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P02LogArgument / pow2z q11EdgeS000G017082P02LogK) = N3.frac (5679467462999447696088688307886869296630121) (6252252460828717954335228162878112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6252252460828717954335228162878112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998782527459 : Int) * 6252252460828717954335228162878112100000000 ≤ (5679467462999447696088688307886869296630121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5092475593855299184552596206010378201840896 rfl
  have hInt18 : (5679467462999447696088688307886869296630121 : Int) * 1099511627776 < ((998782527459 : Int)+1) * 6252252460828717954335228162878112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159776866973418769782631956867733898159103 rfl
  have hBridge19 : (rdn (q11EdgeS000G017082P02LogArgument / pow2z q11EdgeS000G017082P02LogK)) = N3.frac (998782527459) 1099511627776 := root129_rdn_cert (998782527459 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P02LogDown = N3.frac (998782527459) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998782527459 : Int) * 1099511627776 = (998782527459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G017082P02LogArgument / pow2z q11EdgeS000G017082P02LogK)) = q11EdgeS000G017082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P02LogUp_exact : rup (q11EdgeS000G017082P02LogArgument / pow2z q11EdgeS000G017082P02LogK) = q11EdgeS000G017082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G017082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P02LogArgument = N3.frac (5679467462999447696088688307886869296630121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6252252460828717954335228162878112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5679467462999447696088688307886869296630121 : Int) * 1 * (6252252460828717954335228162878112100000000 : Int) = (5679467462999447696088688307886869296630121 : Int) * 1563063115207179488583807040719528025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P02LogArgument / pow2z q11EdgeS000G017082P02LogK) = N3.frac (5679467462999447696088688307886869296630121) (6252252460828717954335228162878112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6252252460828717954335228162878112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998782527460 : Int)-1) * 6252252460828717954335228162878112100000000 < (5679467462999447696088688307886869296630121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5092475593855299184552596206010378201840895 rfl
  have hInt18 : (5679467462999447696088688307886869296630121 : Int) * 1099511627776 ≤ (998782527460 : Int) * 6252252460828717954335228162878112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1159776866973418769782631956867733898159104 rfl
  have hBridge19 : (rup (q11EdgeS000G017082P02LogArgument / pow2z q11EdgeS000G017082P02LogK)) = N3.frac (998782527460) 1099511627776 := root129_rup_cert (998782527460 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P02LogUp = N3.frac (249695631865) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998782527460 : Int) * 274877906944 = (249695631865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G017082P02LogArgument / pow2z q11EdgeS000G017082P02LogK)) = q11EdgeS000G017082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P02LogY_exact : logCoordinate q11EdgeS000G017082P02LogDown = q11EdgeS000G017082P02LogY := by
  have hBridge1 : q11EdgeS000G017082P02LogDown = N3.frac (998782527459) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998782527459 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-100729100317 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082P02LogDown - (1 : Rat)) = N3.frac (-100729100317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998782527459 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2098294155235 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082P02LogDown + (1 : Rat)) = N3.frac (2098294155235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100729100317 : Int) * 1099511627776 * (2098294155235 : Int) = (-100729100317 : Int) * 1099511627776 * (2098294155235 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082P02LogDown - (1 : Rat)) / (q11EdgeS000G017082P02LogDown + (1 : Rat))) = N3.frac (-100729100317) (2098294155235) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082P02LogDown = ((q11EdgeS000G017082P02LogDown - (1 : Rat)) / (q11EdgeS000G017082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082P02LogDown = N3.frac (-100729100317) (2098294155235) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082P02LogY = N3.frac (-100729100317) (2098294155235) := rfl
  have hInt23 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100729100317 : Int) * 2098294155235 = (-100729100317 : Int) * 2098294155235 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082P02LogDown = q11EdgeS000G017082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082P02LogH0 : Rat := ((1147442385379199680976630634217135347640974972665417935333818281067441175736715770496120101352996498556446215111930351005211612 : Rat) / 1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125)
def q11EdgeS000G017082P02LogH1 : Rat := ((86924864205476413087151462220435161586864586114473812560989021108589989524633091499954172815910246183 : Rat) / 260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125)
def q11EdgeS000G017082P02LogH2 : Rat := ((11848872606139677629689630116156716176670538857956131943783848040406389429472 : Rat) / 59146828188365546620031653597504601818593847557817471513916044233379828078125)
def q11EdgeS000G017082P02LogH3 : Rat := ((1922559865671112017287691055278672261201404908763423 : Rat) / 13433795049185159235506094388929728487700359034333125)
def q11EdgeS000G017082P02LogH4 : Rat := ((48522539145683035302461876 : Rat) / 435880997827442865512617275)
def q11EdgeS000G017082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P02LogP1 : Rat := ((10146351650672249500489 : Rat) / 4402838361893362277905225)
def q11EdgeS000G017082P02LogP2 : Rat := ((102948451819099482157448401304607710011239121 : Rat) / 19384985640959825736661030864256462464214082300625)
def q11EdgeS000G017082P02LogP3 : Rat := ((1044551194048872577613877656637011846903071722892053313668185430169 : Rat) / 85348958424769908542614218755417895842126764152694764089344941173708265625)
def q11EdgeS000G017082P02LogP4 : Rat := ((10598383731949447476946863724071617742083118235304293218339084258482187820572137840852641 : Rat) / 375777668300218625845074275147173518860022310725228532166195708573849262424679983711440892875390625)
def q11EdgeS000G017082P02LogP5 : Rat := ((107534928273123192294101907445636273876856620496302330015981416106485412495862348449246130638911692890106441449 : Rat) / 1654488333535041824295996432482076498820474024619890036303404272210125472704243815461832467559018121875026753267578603515625)
def q11EdgeS000G017082P02LogP6 : Rat := ((1091087196988925454603255683262849994011487163222577027682609448306145179143015235144592001388545384450449184843644968884131575368561 : Rat) / 7284444704193102348164319536818796384247762281068544482936853585836188545431417725274536353096982586148031393876426762250765517130467796445556640625)
theorem q11EdgeS000G017082P02LogH6_exact : hsum (q11EdgeS000G017082P02LogY ^ 2) 6 0 = q11EdgeS000G017082P02LogH6 := by
  have hBridge1 : q11EdgeS000G017082P02LogY = N3.frac (-100729100317) (2098294155235) := rfl
  have hInt2 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100729100317 : Int) * (-100729100317 : Int) * (4402838361893362277905225 : Int) = (10146351650672249500489 : Int) * 2098294155235 * 2098294155235 := rfl
  have hBridge6 : (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) = N3.frac (10146351650672249500489) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P02LogY ^ 2) = (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) := pow_two q11EdgeS000G017082P02LogY
  have hBridge8 : (q11EdgeS000G017082P02LogY ^ 2) = N3.frac (10146351650672249500489) (4402838361893362277905225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082P02LogH5_exact : hsum (q11EdgeS000G017082P02LogY ^ 2) 5 1 = q11EdgeS000G017082P02LogH5 := by
  have hBridge1 : q11EdgeS000G017082P02LogY = N3.frac (-100729100317) (2098294155235) := rfl
  have hInt2 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100729100317 : Int) * (-100729100317 : Int) * (4402838361893362277905225 : Int) = (10146351650672249500489 : Int) * 2098294155235 * 2098294155235 := rfl
  have hBridge6 : (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) = N3.frac (10146351650672249500489) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P02LogY ^ 2) = (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) := pow_two q11EdgeS000G017082P02LogY
  have hBridge8 : (q11EdgeS000G017082P02LogY ^ 2) = N3.frac (10146351650672249500489) (4402838361893362277905225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10146351650672249500489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4402838361893362277905225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH6)) = q11EdgeS000G017082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P02LogY ^ 2) 5 0 q11EdgeS000G017082P02LogH6 q11EdgeS000G017082P02LogH5 q11EdgeS000G017082P02LogH6_exact hBridge32
theorem q11EdgeS000G017082P02LogH4_exact : hsum (q11EdgeS000G017082P02LogY ^ 2) 4 2 = q11EdgeS000G017082P02LogH4 := by
  have hBridge1 : q11EdgeS000G017082P02LogY = N3.frac (-100729100317) (2098294155235) := rfl
  have hInt2 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100729100317 : Int) * (-100729100317 : Int) * (4402838361893362277905225 : Int) = (10146351650672249500489 : Int) * 2098294155235 * 2098294155235 := rfl
  have hBridge6 : (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) = N3.frac (10146351650672249500489) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P02LogY ^ 2) = (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) := pow_two q11EdgeS000G017082P02LogY
  have hBridge8 : (q11EdgeS000G017082P02LogY ^ 2) = N3.frac (10146351650672249500489) (4402838361893362277905225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P02LogH4 = N3.frac (48522539145683035302461876) (435880997827442865512617275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48431221980826985056957475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10146351650672249500489 : Int) * (1 : Int) * (48431221980826985056957475 : Int) = (10146351650672249500489 : Int) * 4402838361893362277905225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH5) = N3.frac (10146351650672249500489) (48431221980826985056957475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48431221980826985056957475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435880997827442865512617275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48431221980826985056957475 + (10146351650672249500489 : Int) * 9) * (435880997827442865512617275 : Int) = (48522539145683035302461876 : Int) * 9 * 48431221980826985056957475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH5)) = N3.frac (48522539145683035302461876) (435880997827442865512617275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435880997827442865512617275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435880997827442865512617275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48522539145683035302461876 : Int) * 435880997827442865512617275 = (48522539145683035302461876 : Int) * 435880997827442865512617275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH5)) = q11EdgeS000G017082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P02LogY ^ 2) 4 1 q11EdgeS000G017082P02LogH5 q11EdgeS000G017082P02LogH4 q11EdgeS000G017082P02LogH5_exact hBridge32
theorem q11EdgeS000G017082P02LogH3_exact : hsum (q11EdgeS000G017082P02LogY ^ 2) 3 3 = q11EdgeS000G017082P02LogH3 := by
  have hBridge1 : q11EdgeS000G017082P02LogY = N3.frac (-100729100317) (2098294155235) := rfl
  have hInt2 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100729100317 : Int) * (-100729100317 : Int) * (4402838361893362277905225 : Int) = (10146351650672249500489 : Int) * 2098294155235 * 2098294155235 := rfl
  have hBridge6 : (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) = N3.frac (10146351650672249500489) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P02LogY ^ 2) = (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) := pow_two q11EdgeS000G017082P02LogY
  have hBridge8 : (q11EdgeS000G017082P02LogY ^ 2) = N3.frac (10146351650672249500489) (4402838361893362277905225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P02LogH3 = N3.frac (1922559865671112017287691055278672261201404908763423) (13433795049185159235506094388929728487700359034333125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P02LogH4 = N3.frac (48522539145683035302461876) (435880997827442865512617275) := rfl
  have hInt19 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435880997827442865512617275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1919113578455022747929442055561389783957194147761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10146351650672249500489 : Int) * (48522539145683035302461876 : Int) * (1919113578455022747929442055561389783957194147761875 : Int) = (492326745155609908321285673897496749172965857364 : Int) * 4402838361893362277905225 * 435880997827442865512617275 := rfl
  have hBridge23 : ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH4) = N3.frac (492326745155609908321285673897496749172965857364) (1919113578455022747929442055561389783957194147761875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1919113578455022747929442055561389783957194147761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13433795049185159235506094388929728487700359034333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1919113578455022747929442055561389783957194147761875 + (492326745155609908321285673897496749172965857364 : Int) * 7) * (13433795049185159235506094388929728487700359034333125 : Int) = (1922559865671112017287691055278672261201404908763423 : Int) * 7 * 1919113578455022747929442055561389783957194147761875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH4)) = N3.frac (1922559865671112017287691055278672261201404908763423) (13433795049185159235506094388929728487700359034333125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13433795049185159235506094388929728487700359034333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13433795049185159235506094388929728487700359034333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1922559865671112017287691055278672261201404908763423 : Int) * 13433795049185159235506094388929728487700359034333125 = (1922559865671112017287691055278672261201404908763423 : Int) * 13433795049185159235506094388929728487700359034333125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH4)) = q11EdgeS000G017082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P02LogY ^ 2) 3 2 q11EdgeS000G017082P02LogH4 q11EdgeS000G017082P02LogH3 q11EdgeS000G017082P02LogH4_exact hBridge32
theorem q11EdgeS000G017082P02LogH2_exact : hsum (q11EdgeS000G017082P02LogY ^ 2) 2 4 = q11EdgeS000G017082P02LogH2 := by
  have hBridge1 : q11EdgeS000G017082P02LogY = N3.frac (-100729100317) (2098294155235) := rfl
  have hInt2 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100729100317 : Int) * (-100729100317 : Int) * (4402838361893362277905225 : Int) = (10146351650672249500489 : Int) * 2098294155235 * 2098294155235 := rfl
  have hBridge6 : (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) = N3.frac (10146351650672249500489) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P02LogY ^ 2) = (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) := pow_two q11EdgeS000G017082P02LogY
  have hBridge8 : (q11EdgeS000G017082P02LogY ^ 2) = N3.frac (10146351650672249500489) (4402838361893362277905225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P02LogH2 = N3.frac (11848872606139677629689630116156716176670538857956131943783848040406389429472) (59146828188365546620031653597504601818593847557817471513916044233379828078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P02LogH3 = N3.frac (1922559865671112017287691055278672261201404908763423) (13433795049185159235506094388929728487700359034333125) := rfl
  have hInt19 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13433795049185159235506094388929728487700359034333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59146828188365546620031653597504601818593847557817471513916044233379828078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10146351650672249500489 : Int) * (1922559865671112017287691055278672261201404908763423 : Int) * (59146828188365546620031653597504601818593847557817471513916044233379828078125 : Int) = (19506968466568305683299396655795812951769346392637641000639193730423813847 : Int) * 4402838361893362277905225 * 13433795049185159235506094388929728487700359034333125 := rfl
  have hBridge23 : ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH3) = N3.frac (19506968466568305683299396655795812951769346392637641000639193730423813847) (59146828188365546620031653597504601818593847557817471513916044233379828078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59146828188365546620031653597504601818593847557817471513916044233379828078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59146828188365546620031653597504601818593847557817471513916044233379828078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59146828188365546620031653597504601818593847557817471513916044233379828078125 + (19506968466568305683299396655795812951769346392637641000639193730423813847 : Int) * 5) * (59146828188365546620031653597504601818593847557817471513916044233379828078125 : Int) = (11848872606139677629689630116156716176670538857956131943783848040406389429472 : Int) * 5 * 59146828188365546620031653597504601818593847557817471513916044233379828078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH3)) = N3.frac (11848872606139677629689630116156716176670538857956131943783848040406389429472) (59146828188365546620031653597504601818593847557817471513916044233379828078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59146828188365546620031653597504601818593847557817471513916044233379828078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59146828188365546620031653597504601818593847557817471513916044233379828078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11848872606139677629689630116156716176670538857956131943783848040406389429472 : Int) * 59146828188365546620031653597504601818593847557817471513916044233379828078125 = (11848872606139677629689630116156716176670538857956131943783848040406389429472 : Int) * 59146828188365546620031653597504601818593847557817471513916044233379828078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH3)) = q11EdgeS000G017082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P02LogY ^ 2) 2 3 q11EdgeS000G017082P02LogH3 q11EdgeS000G017082P02LogH2 q11EdgeS000G017082P02LogH3_exact hBridge32
theorem q11EdgeS000G017082P02LogH1_exact : hsum (q11EdgeS000G017082P02LogY ^ 2) 1 5 = q11EdgeS000G017082P02LogH1 := by
  have hBridge1 : q11EdgeS000G017082P02LogY = N3.frac (-100729100317) (2098294155235) := rfl
  have hInt2 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100729100317 : Int) * (-100729100317 : Int) * (4402838361893362277905225 : Int) = (10146351650672249500489 : Int) * 2098294155235 * 2098294155235 := rfl
  have hBridge6 : (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) = N3.frac (10146351650672249500489) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P02LogY ^ 2) = (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) := pow_two q11EdgeS000G017082P02LogY
  have hBridge8 : (q11EdgeS000G017082P02LogY ^ 2) = N3.frac (10146351650672249500489) (4402838361893362277905225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P02LogH1 = N3.frac (86924864205476413087151462220435161586864586114473812560989021108589989524633091499954172815910246183) (260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P02LogH2 = N3.frac (11848872606139677629689630116156716176670538857956131943783848040406389429472) (59146828188365546620031653597504601818593847557817471513916044233379828078125) := rfl
  have hInt19 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59146828188365546620031653597504601818593847557817471513916044233379828078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10146351650672249500489 : Int) * (11848872606139677629689630116156716176670538857956131943783848040406389429472 : Int) * (260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125 : Int) = (120222828125910516939304661438078730199432336946021630597812428030809904532015262611326561695011808 : Int) * 4402838361893362277905225 * 59146828188365546620031653597504601818593847557817471513916044233379828078125 := rfl
  have hBridge23 : ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH2) = N3.frac (120222828125910516939304661438078730199432336946021630597812428030809904532015262611326561695011808) (260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125 + (120222828125910516939304661438078730199432336946021630597812428030809904532015262611326561695011808 : Int) * 3) * (260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125 : Int) = (86924864205476413087151462220435161586864586114473812560989021108589989524633091499954172815910246183 : Int) * 3 * 260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH2)) = N3.frac (86924864205476413087151462220435161586864586114473812560989021108589989524633091499954172815910246183) (260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86924864205476413087151462220435161586864586114473812560989021108589989524633091499954172815910246183 : Int) * 260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125 = (86924864205476413087151462220435161586864586114473812560989021108589989524633091499954172815910246183 : Int) * 260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH2)) = q11EdgeS000G017082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P02LogY ^ 2) 1 4 q11EdgeS000G017082P02LogH2 q11EdgeS000G017082P02LogH1 q11EdgeS000G017082P02LogH2_exact hBridge32
theorem q11EdgeS000G017082P02LogH0_exact : hsum (q11EdgeS000G017082P02LogY ^ 2) 0 6 = q11EdgeS000G017082P02LogH0 := by
  have hBridge1 : q11EdgeS000G017082P02LogY = N3.frac (-100729100317) (2098294155235) := rfl
  have hInt2 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100729100317 : Int) * (-100729100317 : Int) * (4402838361893362277905225 : Int) = (10146351650672249500489 : Int) * 2098294155235 * 2098294155235 := rfl
  have hBridge6 : (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) = N3.frac (10146351650672249500489) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P02LogY ^ 2) = (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) := pow_two q11EdgeS000G017082P02LogY
  have hBridge8 : (q11EdgeS000G017082P02LogY ^ 2) = N3.frac (10146351650672249500489) (4402838361893362277905225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P02LogH0 = N3.frac (1147442385379199680976630634217135347640974972665417935333818281067441175736715770496120101352996498556446215111930351005211612) (1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P02LogH1 = N3.frac (86924864205476413087151462220435161586864586114473812560989021108589989524633091499954172815910246183) (260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125) := rfl
  have hInt19 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10146351650672249500489 : Int) * (86924864205476413087151462220435161586864586114473812560989021108589989524633091499954172815910246183 : Int) * (1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125 : Int) = (881970239415696739505106507056333958386473603834140175559120425824223152674806381070201334596940097052675097498378768883487 : Int) * 4402838361893362277905225 * 260413924132051507710636472676991248569995461332583372791173626041677538860303228712028538762645703125 := rfl
  have hBridge23 : ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH1) = N3.frac (881970239415696739505106507056333958386473603834140175559120425824223152674806381070201334596940097052675097498378768883487) (1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125 + (881970239415696739505106507056333958386473603834140175559120425824223152674806381070201334596940097052675097498378768883487 : Int) * 1) * (1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125 : Int) = (1147442385379199680976630634217135347640974972665417935333818281067441175736715770496120101352996498556446215111930351005211612 : Int) * 1 * 1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH1)) = N3.frac (1147442385379199680976630634217135347640974972665417935333818281067441175736715770496120101352996498556446215111930351005211612) (1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1147442385379199680976630634217135347640974972665417935333818281067441175736715770496120101352996498556446215111930351005211612 : Int) * 1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125 = (1147442385379199680976630634217135347640974972665417935333818281067441175736715770496120101352996498556446215111930351005211612 : Int) * 1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P02LogY ^ 2) * q11EdgeS000G017082P02LogH1)) = q11EdgeS000G017082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P02LogY ^ 2) 0 5 q11EdgeS000G017082P02LogH1 q11EdgeS000G017082P02LogH0 q11EdgeS000G017082P02LogH1_exact hBridge32
theorem q11EdgeS000G017082P02LogP0_exact : (q11EdgeS000G017082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P02LogP0 := by
  have hBridge1 : q11EdgeS000G017082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082P02LogP1_exact : (q11EdgeS000G017082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P02LogP1 := by
  have hBridge1 : q11EdgeS000G017082P02LogP1 = N3.frac (10146351650672249500489) (4402838361893362277905225) := rfl
  have hBridge2 : q11EdgeS000G017082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P02LogY = N3.frac (-100729100317) (2098294155235) := rfl
  have hInt4 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100729100317 : Int) * (-100729100317 : Int) * (4402838361893362277905225 : Int) = (10146351650672249500489 : Int) * 2098294155235 * 2098294155235 := rfl
  have hBridge8 : (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) = N3.frac (10146351650672249500489) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P02LogY ^ 2) = (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) := pow_two q11EdgeS000G017082P02LogY
  have hBridge10 : (q11EdgeS000G017082P02LogY ^ 2) = N3.frac (10146351650672249500489) (4402838361893362277905225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10146351650672249500489 : Int) * (4402838361893362277905225 : Int) = (10146351650672249500489 : Int) * 1 * 4402838361893362277905225 := rfl
  have hBridge15 : (q11EdgeS000G017082P02LogP0 * (q11EdgeS000G017082P02LogY ^ 2)) = N3.frac (10146351650672249500489) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10146351650672249500489 : Int) * 4402838361893362277905225 = (10146351650672249500489 : Int) * 4402838361893362277905225 := rfl
  have hBridge19 : (q11EdgeS000G017082P02LogP0 * (q11EdgeS000G017082P02LogY ^ 2)) = q11EdgeS000G017082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P02LogY ^ 2) 0 q11EdgeS000G017082P02LogP0 q11EdgeS000G017082P02LogP1 q11EdgeS000G017082P02LogP0_exact hBridge19
theorem q11EdgeS000G017082P02LogP2_exact : (q11EdgeS000G017082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P02LogP2 := by
  have hBridge1 : q11EdgeS000G017082P02LogP2 = N3.frac (102948451819099482157448401304607710011239121) (19384985640959825736661030864256462464214082300625) := rfl
  have hBridge2 : q11EdgeS000G017082P02LogP1 = N3.frac (10146351650672249500489) (4402838361893362277905225) := rfl
  have hBridge3 : q11EdgeS000G017082P02LogY = N3.frac (-100729100317) (2098294155235) := rfl
  have hInt4 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100729100317 : Int) * (-100729100317 : Int) * (4402838361893362277905225 : Int) = (10146351650672249500489 : Int) * 2098294155235 * 2098294155235 := rfl
  have hBridge8 : (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) = N3.frac (10146351650672249500489) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P02LogY ^ 2) = (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) := pow_two q11EdgeS000G017082P02LogY
  have hBridge10 : (q11EdgeS000G017082P02LogY ^ 2) = N3.frac (10146351650672249500489) (4402838361893362277905225) := hBridge9.trans hBridge8
  have hInt11 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19384985640959825736661030864256462464214082300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10146351650672249500489 : Int) * (10146351650672249500489 : Int) * (19384985640959825736661030864256462464214082300625 : Int) = (102948451819099482157448401304607710011239121 : Int) * 4402838361893362277905225 * 4402838361893362277905225 := rfl
  have hBridge15 : (q11EdgeS000G017082P02LogP1 * (q11EdgeS000G017082P02LogY ^ 2)) = N3.frac (102948451819099482157448401304607710011239121) (19384985640959825736661030864256462464214082300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19384985640959825736661030864256462464214082300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19384985640959825736661030864256462464214082300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102948451819099482157448401304607710011239121 : Int) * 19384985640959825736661030864256462464214082300625 = (102948451819099482157448401304607710011239121 : Int) * 19384985640959825736661030864256462464214082300625 := rfl
  have hBridge19 : (q11EdgeS000G017082P02LogP1 * (q11EdgeS000G017082P02LogY ^ 2)) = q11EdgeS000G017082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P02LogY ^ 2) 1 q11EdgeS000G017082P02LogP1 q11EdgeS000G017082P02LogP2 q11EdgeS000G017082P02LogP1_exact hBridge19
theorem q11EdgeS000G017082P02LogP3_exact : (q11EdgeS000G017082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P02LogP3 := by
  have hBridge1 : q11EdgeS000G017082P02LogP3 = N3.frac (1044551194048872577613877656637011846903071722892053313668185430169) (85348958424769908542614218755417895842126764152694764089344941173708265625) := rfl
  have hBridge2 : q11EdgeS000G017082P02LogP2 = N3.frac (102948451819099482157448401304607710011239121) (19384985640959825736661030864256462464214082300625) := rfl
  have hBridge3 : q11EdgeS000G017082P02LogY = N3.frac (-100729100317) (2098294155235) := rfl
  have hInt4 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100729100317 : Int) * (-100729100317 : Int) * (4402838361893362277905225 : Int) = (10146351650672249500489 : Int) * 2098294155235 * 2098294155235 := rfl
  have hBridge8 : (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) = N3.frac (10146351650672249500489) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P02LogY ^ 2) = (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) := pow_two q11EdgeS000G017082P02LogY
  have hBridge10 : (q11EdgeS000G017082P02LogY ^ 2) = N3.frac (10146351650672249500489) (4402838361893362277905225) := hBridge9.trans hBridge8
  have hInt11 : (19384985640959825736661030864256462464214082300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85348958424769908542614218755417895842126764152694764089344941173708265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102948451819099482157448401304607710011239121 : Int) * (10146351650672249500489 : Int) * (85348958424769908542614218755417895842126764152694764089344941173708265625 : Int) = (1044551194048872577613877656637011846903071722892053313668185430169 : Int) * 19384985640959825736661030864256462464214082300625 * 4402838361893362277905225 := rfl
  have hBridge15 : (q11EdgeS000G017082P02LogP2 * (q11EdgeS000G017082P02LogY ^ 2)) = N3.frac (1044551194048872577613877656637011846903071722892053313668185430169) (85348958424769908542614218755417895842126764152694764089344941173708265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85348958424769908542614218755417895842126764152694764089344941173708265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85348958424769908542614218755417895842126764152694764089344941173708265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1044551194048872577613877656637011846903071722892053313668185430169 : Int) * 85348958424769908542614218755417895842126764152694764089344941173708265625 = (1044551194048872577613877656637011846903071722892053313668185430169 : Int) * 85348958424769908542614218755417895842126764152694764089344941173708265625 := rfl
  have hBridge19 : (q11EdgeS000G017082P02LogP2 * (q11EdgeS000G017082P02LogY ^ 2)) = q11EdgeS000G017082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P02LogY ^ 2) 2 q11EdgeS000G017082P02LogP2 q11EdgeS000G017082P02LogP3 q11EdgeS000G017082P02LogP2_exact hBridge19
theorem q11EdgeS000G017082P02LogP4_exact : (q11EdgeS000G017082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P02LogP4 := by
  have hBridge1 : q11EdgeS000G017082P02LogP4 = N3.frac (10598383731949447476946863724071617742083118235304293218339084258482187820572137840852641) (375777668300218625845074275147173518860022310725228532166195708573849262424679983711440892875390625) := rfl
  have hBridge2 : q11EdgeS000G017082P02LogP3 = N3.frac (1044551194048872577613877656637011846903071722892053313668185430169) (85348958424769908542614218755417895842126764152694764089344941173708265625) := rfl
  have hBridge3 : q11EdgeS000G017082P02LogY = N3.frac (-100729100317) (2098294155235) := rfl
  have hInt4 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100729100317 : Int) * (-100729100317 : Int) * (4402838361893362277905225 : Int) = (10146351650672249500489 : Int) * 2098294155235 * 2098294155235 := rfl
  have hBridge8 : (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) = N3.frac (10146351650672249500489) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P02LogY ^ 2) = (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) := pow_two q11EdgeS000G017082P02LogY
  have hBridge10 : (q11EdgeS000G017082P02LogY ^ 2) = N3.frac (10146351650672249500489) (4402838361893362277905225) := hBridge9.trans hBridge8
  have hInt11 : (85348958424769908542614218755417895842126764152694764089344941173708265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (375777668300218625845074275147173518860022310725228532166195708573849262424679983711440892875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1044551194048872577613877656637011846903071722892053313668185430169 : Int) * (10146351650672249500489 : Int) * (375777668300218625845074275147173518860022310725228532166195708573849262424679983711440892875390625 : Int) = (10598383731949447476946863724071617742083118235304293218339084258482187820572137840852641 : Int) * 85348958424769908542614218755417895842126764152694764089344941173708265625 * 4402838361893362277905225 := rfl
  have hBridge15 : (q11EdgeS000G017082P02LogP3 * (q11EdgeS000G017082P02LogY ^ 2)) = N3.frac (10598383731949447476946863724071617742083118235304293218339084258482187820572137840852641) (375777668300218625845074275147173518860022310725228532166195708573849262424679983711440892875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (375777668300218625845074275147173518860022310725228532166195708573849262424679983711440892875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (375777668300218625845074275147173518860022310725228532166195708573849262424679983711440892875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10598383731949447476946863724071617742083118235304293218339084258482187820572137840852641 : Int) * 375777668300218625845074275147173518860022310725228532166195708573849262424679983711440892875390625 = (10598383731949447476946863724071617742083118235304293218339084258482187820572137840852641 : Int) * 375777668300218625845074275147173518860022310725228532166195708573849262424679983711440892875390625 := rfl
  have hBridge19 : (q11EdgeS000G017082P02LogP3 * (q11EdgeS000G017082P02LogY ^ 2)) = q11EdgeS000G017082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P02LogY ^ 2) 3 q11EdgeS000G017082P02LogP3 q11EdgeS000G017082P02LogP4 q11EdgeS000G017082P02LogP3_exact hBridge19
theorem q11EdgeS000G017082P02LogP5_exact : (q11EdgeS000G017082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P02LogP5 := by
  have hBridge1 : q11EdgeS000G017082P02LogP5 = N3.frac (107534928273123192294101907445636273876856620496302330015981416106485412495862348449246130638911692890106441449) (1654488333535041824295996432482076498820474024619890036303404272210125472704243815461832467559018121875026753267578603515625) := rfl
  have hBridge2 : q11EdgeS000G017082P02LogP4 = N3.frac (10598383731949447476946863724071617742083118235304293218339084258482187820572137840852641) (375777668300218625845074275147173518860022310725228532166195708573849262424679983711440892875390625) := rfl
  have hBridge3 : q11EdgeS000G017082P02LogY = N3.frac (-100729100317) (2098294155235) := rfl
  have hInt4 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100729100317 : Int) * (-100729100317 : Int) * (4402838361893362277905225 : Int) = (10146351650672249500489 : Int) * 2098294155235 * 2098294155235 := rfl
  have hBridge8 : (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) = N3.frac (10146351650672249500489) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P02LogY ^ 2) = (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) := pow_two q11EdgeS000G017082P02LogY
  have hBridge10 : (q11EdgeS000G017082P02LogY ^ 2) = N3.frac (10146351650672249500489) (4402838361893362277905225) := hBridge9.trans hBridge8
  have hInt11 : (375777668300218625845074275147173518860022310725228532166195708573849262424679983711440892875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1654488333535041824295996432482076498820474024619890036303404272210125472704243815461832467559018121875026753267578603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10598383731949447476946863724071617742083118235304293218339084258482187820572137840852641 : Int) * (10146351650672249500489 : Int) * (1654488333535041824295996432482076498820474024619890036303404272210125472704243815461832467559018121875026753267578603515625 : Int) = (107534928273123192294101907445636273876856620496302330015981416106485412495862348449246130638911692890106441449 : Int) * 375777668300218625845074275147173518860022310725228532166195708573849262424679983711440892875390625 * 4402838361893362277905225 := rfl
  have hBridge15 : (q11EdgeS000G017082P02LogP4 * (q11EdgeS000G017082P02LogY ^ 2)) = N3.frac (107534928273123192294101907445636273876856620496302330015981416106485412495862348449246130638911692890106441449) (1654488333535041824295996432482076498820474024619890036303404272210125472704243815461832467559018121875026753267578603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1654488333535041824295996432482076498820474024619890036303404272210125472704243815461832467559018121875026753267578603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1654488333535041824295996432482076498820474024619890036303404272210125472704243815461832467559018121875026753267578603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107534928273123192294101907445636273876856620496302330015981416106485412495862348449246130638911692890106441449 : Int) * 1654488333535041824295996432482076498820474024619890036303404272210125472704243815461832467559018121875026753267578603515625 = (107534928273123192294101907445636273876856620496302330015981416106485412495862348449246130638911692890106441449 : Int) * 1654488333535041824295996432482076498820474024619890036303404272210125472704243815461832467559018121875026753267578603515625 := rfl
  have hBridge19 : (q11EdgeS000G017082P02LogP4 * (q11EdgeS000G017082P02LogY ^ 2)) = q11EdgeS000G017082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P02LogY ^ 2) 4 q11EdgeS000G017082P02LogP4 q11EdgeS000G017082P02LogP5 q11EdgeS000G017082P02LogP4_exact hBridge19
theorem q11EdgeS000G017082P02LogP6_exact : (q11EdgeS000G017082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P02LogP6 := by
  have hBridge1 : q11EdgeS000G017082P02LogP6 = N3.frac (1091087196988925454603255683262849994011487163222577027682609448306145179143015235144592001388545384450449184843644968884131575368561) (7284444704193102348164319536818796384247762281068544482936853585836188545431417725274536353096982586148031393876426762250765517130467796445556640625) := rfl
  have hBridge2 : q11EdgeS000G017082P02LogP5 = N3.frac (107534928273123192294101907445636273876856620496302330015981416106485412495862348449246130638911692890106441449) (1654488333535041824295996432482076498820474024619890036303404272210125472704243815461832467559018121875026753267578603515625) := rfl
  have hBridge3 : q11EdgeS000G017082P02LogY = N3.frac (-100729100317) (2098294155235) := rfl
  have hInt4 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100729100317 : Int) * (-100729100317 : Int) * (4402838361893362277905225 : Int) = (10146351650672249500489 : Int) * 2098294155235 * 2098294155235 := rfl
  have hBridge8 : (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) = N3.frac (10146351650672249500489) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P02LogY ^ 2) = (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) := pow_two q11EdgeS000G017082P02LogY
  have hBridge10 : (q11EdgeS000G017082P02LogY ^ 2) = N3.frac (10146351650672249500489) (4402838361893362277905225) := hBridge9.trans hBridge8
  have hInt11 : (1654488333535041824295996432482076498820474024619890036303404272210125472704243815461832467559018121875026753267578603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7284444704193102348164319536818796384247762281068544482936853585836188545431417725274536353096982586148031393876426762250765517130467796445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107534928273123192294101907445636273876856620496302330015981416106485412495862348449246130638911692890106441449 : Int) * (10146351650672249500489 : Int) * (7284444704193102348164319536818796384247762281068544482936853585836188545431417725274536353096982586148031393876426762250765517130467796445556640625 : Int) = (1091087196988925454603255683262849994011487163222577027682609448306145179143015235144592001388545384450449184843644968884131575368561 : Int) * 1654488333535041824295996432482076498820474024619890036303404272210125472704243815461832467559018121875026753267578603515625 * 4402838361893362277905225 := rfl
  have hBridge15 : (q11EdgeS000G017082P02LogP5 * (q11EdgeS000G017082P02LogY ^ 2)) = N3.frac (1091087196988925454603255683262849994011487163222577027682609448306145179143015235144592001388545384450449184843644968884131575368561) (7284444704193102348164319536818796384247762281068544482936853585836188545431417725274536353096982586148031393876426762250765517130467796445556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7284444704193102348164319536818796384247762281068544482936853585836188545431417725274536353096982586148031393876426762250765517130467796445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7284444704193102348164319536818796384247762281068544482936853585836188545431417725274536353096982586148031393876426762250765517130467796445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1091087196988925454603255683262849994011487163222577027682609448306145179143015235144592001388545384450449184843644968884131575368561 : Int) * 7284444704193102348164319536818796384247762281068544482936853585836188545431417725274536353096982586148031393876426762250765517130467796445556640625 = (1091087196988925454603255683262849994011487163222577027682609448306145179143015235144592001388545384450449184843644968884131575368561 : Int) * 7284444704193102348164319536818796384247762281068544482936853585836188545431417725274536353096982586148031393876426762250765517130467796445556640625 := rfl
  have hBridge19 : (q11EdgeS000G017082P02LogP5 * (q11EdgeS000G017082P02LogY ^ 2)) = q11EdgeS000G017082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P02LogY ^ 2) 5 q11EdgeS000G017082P02LogP5 q11EdgeS000G017082P02LogP6 q11EdgeS000G017082P02LogP5_exact hBridge19
def q11EdgeS000G017082P02LogPositive : QI := ⟨((1418600941679 : Rat) / 1099511627776), ((1418600941681 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G017082P02LogPositive_exact : logPos q11EdgeS000G017082P02LogArgument q11EdgeS000G017082P02LogK = q11EdgeS000G017082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082P02LogArgument q11EdgeS000G017082P02LogK q11EdgeS000G017082P02LogDown q11EdgeS000G017082P02LogUp q11EdgeS000G017082P02LogY q11EdgeS000G017082P02LogH0 q11EdgeS000G017082P02LogP6 q11EdgeS000G017082P02LogPositive
    q11EdgeS000G017082P02LogDown_exact q11EdgeS000G017082P02LogUp_exact q11EdgeS000G017082P02LogY_exact q11EdgeS000G017082P02LogH0_exact q11EdgeS000G017082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P02LogDown = N3.frac (998782527459) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082P02LogUp = N3.frac (249695631865) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G017082P02LogY = N3.frac (-100729100317) (2098294155235) := rfl
  have hBridge7 : q11EdgeS000G017082P02LogH0 = N3.frac (1147442385379199680976630634217135347640974972665417935333818281067441175736715770496120101352996498556446215111930351005211612) (1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125) := rfl
  have hBridge8 : q11EdgeS000G017082P02LogP6 = N3.frac (1091087196988925454603255683262849994011487163222577027682609448306145179143015235144592001388545384450449184843644968884131575368561) (7284444704193102348164319536818796384247762281068544482936853585836188545431417725274536353096982586148031393876426762250765517130467796445556640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998782527459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998782527458 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2098294155235 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2098294155234 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100729100317 : Int) * 1 < (0 : Int) * 2098294155235 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100729100316 rfl
  have hBridge16 : q11EdgeS000G017082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G017082P02LogY) = N3.frac (100729100317) (2098294155235) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100729100317) (2098294155235))
  have hInt18 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2405821017711623939645221865091073828010209041066552559702764688611701804106785285140423579308978912474250166094998704892001096825146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100729100317 : Int) * (1147442385379199680976630634217135347640974972665417935333818281067441175736715770496120101352996498556446215111930351005211612 : Int) * (2405821017711623939645221865091073828010209041066552559702764688611701804106785285140423579308978912474250166094998704892001096825146484375 : Int) = (-115580839144839178750269423686713159192894437321301216084971200516290784033280069226419630548466191731642016489024593709920982254961281004 : Int) * 2098294155235 * 1146560415139783984237125527710079013682588499061583795158259160641616952584040964115049900018399558459393540014431972236328125 := rfl
  have hBridge22 : (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogH0) = N3.frac (-115580839144839178750269423686713159192894437321301216084971200516290784033280069226419630548466191731642016489024593709920982254961281004) (2405821017711623939645221865091073828010209041066552559702764688611701804106785285140423579308978912474250166094998704892001096825146484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2405821017711623939645221865091073828010209041066552559702764688611701804106785285140423579308978912474250166094998704892001096825146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2405821017711623939645221865091073828010209041066552559702764688611701804106785285140423579308978912474250166094998704892001096825146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-115580839144839178750269423686713159192894437321301216084971200516290784033280069226419630548466191731642016489024593709920982254961281004 : Int) * (2405821017711623939645221865091073828010209041066552559702764688611701804106785285140423579308978912474250166094998704892001096825146484375 : Int) = (-231161678289678357500538847373426318385788874642602432169942401032581568066560138452839261096932383463284032978049187419841964509922562008 : Int) * 1 * 2405821017711623939645221865091073828010209041066552559702764688611701804106785285140423579308978912474250166094998704892001096825146484375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogH0)) = N3.frac (-231161678289678357500538847373426318385788874642602432169942401032581568066560138452839261096932383463284032978049187419841964509922562008) (2405821017711623939645221865091073828010209041066552559702764688611701804106785285140423579308978912474250166094998704892001096825146484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7284444704193102348164319536818796384247762281068544482936853585836188545431417725274536353096982586148031393876426762250765517130467796445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15284907746940935153955345715477802838354630816493818178955005066741025805028200074483338565477930751628989146272196445077316217999342846223101206909578857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100729100317 : Int) * (1091087196988925454603255683262849994011487163222577027682609448306145179143015235144592001388545384450449184843644968884131575368561 : Int) * (15284907746940935153955345715477802838354630816493818178955005066741025805028200074483338565477930751628989146272196445077316217999342846223101206909578857421875 : Int) = (109904231720091812454766171154183994926105939714604714420701253154761723477462717710738951707902591325016627855826390030662033004727027216933837 : Int) * 2098294155235 * 7284444704193102348164319536818796384247762281068544482936853585836188545431417725274536353096982586148031393876426762250765517130467796445556640625 := rfl
  have hBridge32 : ((-q11EdgeS000G017082P02LogY) * q11EdgeS000G017082P02LogP6) = N3.frac (109904231720091812454766171154183994926105939714604714420701253154761723477462717710738951707902591325016627855826390030662033004727027216933837) (15284907746940935153955345715477802838354630816493818178955005066741025805028200074483338565477930751628989146272196445077316217999342846223101206909578857421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2098294155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100729100317 : Int) * (-100729100317 : Int) * (4402838361893362277905225 : Int) = (10146351650672249500489 : Int) * 2098294155235 * 2098294155235 := rfl
  have hBridge37 : (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) = N3.frac (10146351650672249500489) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G017082P02LogY ^ 2) = (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogY) := pow_two q11EdgeS000G017082P02LogY
  have hBridge39 : (q11EdgeS000G017082P02LogY ^ 2) = N3.frac (10146351650672249500489) (4402838361893362277905225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4402838361893362277905225 - (10146351650672249500489 : Int) * 1) * (4402838361893362277905225 : Int) = (4392692010242690028404736 : Int) * 1 * 4402838361893362277905225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G017082P02LogY ^ 2)) = N3.frac (4392692010242690028404736) (4402838361893362277905225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15284907746940935153955345715477802838354630816493818178955005066741025805028200074483338565477930751628989146272196445077316217999342846223101206909578857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4402838361893362277905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15249683640080501782004954122258815235154362048747724358682853073012421873250944112262889411361954143787992533999506382607819816031581829698913147289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4392692010242690028404736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (109904231720091812454766171154183994926105939714604714420701253154761723477462717710738951707902591325016627855826390030662033004727027216933837 : Int) * 4402838361893362277905225 * (15249683640080501782004954122258815235154362048747724358682853073012421873250944112262889411361954143787992533999506382607819816031581829698913147289600000000000 : Int) = (109904231720091812454766171154183994926105939714604714420701253154761723477462717710738951707902591325016627855826390030662033004727027216933837 : Int) * 15284907746940935153955345715477802838354630816493818178955005066741025805028200074483338565477930751628989146272196445077316217999342846223101206909578857421875 * (4392692010242690028404736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G017082P02LogY) * q11EdgeS000G017082P02LogP6) / ((1 : Rat) - (q11EdgeS000G017082P02LogY ^ 2))) = N3.frac (109904231720091812454766171154183994926105939714604714420701253154761723477462717710738951707902591325016627855826390030662033004727027216933837) (15249683640080501782004954122258815235154362048747724358682853073012421873250944112262889411361954143787992533999506382607819816031581829698913147289600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15249683640080501782004954122258815235154362048747724358682853073012421873250944112262889411361954143787992533999506382607819816031581829698913147289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7624841820040250891002477061129407617577181024373862179341426536506210936625472056131444705680977071893996266999753191303909908015790914849456573644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (109904231720091812454766171154183994926105939714604714420701253154761723477462717710738951707902591325016627855826390030662033004727027216933837 : Int) * (7624841820040250891002477061129407617577181024373862179341426536506210936625472056131444705680977071893996266999753191303909908015790914849456573644800000000000 : Int) = (109904231720091812454766171154183994926105939714604714420701253154761723477462717710738951707902591325016627855826390030662033004727027216933837 : Int) * 1 * 15249683640080501782004954122258815235154362048747724358682853073012421873250944112262889411361954143787992533999506382607819816031581829698913147289600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G017082P02LogY) * q11EdgeS000G017082P02LogP6) / ((1 : Rat) - (q11EdgeS000G017082P02LogY ^ 2)))) = N3.frac (109904231720091812454766171154183994926105939714604714420701253154761723477462717710738951707902591325016627855826390030662033004727027216933837) (7624841820040250891002477061129407617577181024373862179341426536506210936625472056131444705680977071893996266999753191303909908015790914849456573644800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G017082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G017082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G017082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G017082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((249695631865 : Int) * 1099511627776 - (998782527459 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G017082P02LogUp - q11EdgeS000G017082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998782527459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998782527459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998782527459 : Int) = (1 : Int) * 1099511627776 * (998782527459 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G017082P02LogUp - q11EdgeS000G017082P02LogDown) / q11EdgeS000G017082P02LogDown) = N3.frac (1) (998782527459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2405821017711623939645221865091073828010209041066552559702764688611701804106785285140423579308978912474250166094998704892001096825146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7624841820040250891002477061129407617577181024373862179341426536506210936625472056131444705680977071893996266999753191303909908015790914849456573644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (352267692085859591164314440224178631932065763326072432685573905986586945272096808993272745402461140721502627535388597438240637750329540266044893702389760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-231161678289678357500538847373426318385788874642602432169942401032581568066560138452839261096932383463284032978049187419841964509922562008 : Int) * 7624841820040250891002477061129407617577181024373862179341426536506210936625472056131444705680977071893996266999753191303909908015790914849456573644800000000000 - (109904231720091812454766171154183994926105939714604714420701253154761723477462717710738951707902591325016627855826390030662033004727027216933837 : Int) * 2405821017711623939645221865091073828010209041066552559702764688611701804106785285140423579308978912474250166094998704892001096825146484375) * (352267692085859591164314440224178631932065763326072432685573905986586945272096808993272745402461140721502627535388597438240637750329540266044893702389760000000000 : Int) = (-33847401909912045768667140510538745999612225249466112272319923728057025028763499938556994773197206152852438307079463717598997606417313213029805694370033231705599 : Int) * 2405821017711623939645221865091073828010209041066552559702764688611701804106785285140423579308978912474250166094998704892001096825146484375 * 7624841820040250891002477061129407617577181024373862179341426536506210936625472056131444705680977071893996266999753191303909908015790914849456573644800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P02LogY) * q11EdgeS000G017082P02LogP6) / ((1 : Rat) - (q11EdgeS000G017082P02LogY ^ 2))))) = N3.frac (-33847401909912045768667140510538745999612225249466112272319923728057025028763499938556994773197206152852438307079463717598997606417313213029805694370033231705599) (352267692085859591164314440224178631932065763326072432685573905986586945272096808993272745402461140721502627535388597438240637750329540266044893702389760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G017082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (352267692085859591164314440224178631932065763326072432685573905986586945272096808993272745402461140721502627535388597438240637750329540266044893702389760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17200570902629862849820041026571222262307898599905880502225288378251315687114102001624645771604547886792120485126396359289093640152809583302973325312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-33847401909912045768667140510538745999612225249466112272319923728057025028763499938556994773197206152852438307079463717598997606417313213029805694370033231705599 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 352267692085859591164314440224178631932065763326072432685573905986586945272096808993272745402461140721502627535388597438240637750329540266044893702389760000000000) * (17200570902629862849820041026571222262307898599905880502225288378251315687114102001624645771604547886792120485126396359289093640152809583302973325312000000000000000000000 : Int) = (22192349278976221918925100734796658404313679463004081193866732142152044090397185702496507619930835680675845714826737505874403879367491772734594745508991532423975524954333 : Int) * 352267692085859591164314440224178631932065763326072432685573905986586945272096808993272745402461140721502627535388597438240637750329540266044893702389760000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P02LogY) * q11EdgeS000G017082P02LogP6) / ((1 : Rat) - (q11EdgeS000G017082P02LogY ^ 2))))) + ((q11EdgeS000G017082P02LogK : Rat) * L2.lo)) = N3.frac (22192349278976221918925100734796658404313679463004081193866732142152044090397185702496507619930835680675845714826737505874403879367491772734594745508991532423975524954333) (17200570902629862849820041026571222262307898599905880502225288378251315687114102001624645771604547886792120485126396359289093640152809583302973325312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2405821017711623939645221865091073828010209041066552559702764688611701804106785285140423579308978912474250166094998704892001096825146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7624841820040250891002477061129407617577181024373862179341426536506210936625472056131444705680977071893996266999753191303909908015790914849456573644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1761338460429297955821572201120893159660328816630362163427869529932934726360484044966363727012305703607513137676942987191203188751647701330224468511948800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-231161678289678357500538847373426318385788874642602432169942401032581568066560138452839261096932383463284032978049187419841964509922562008 : Int) * 7624841820040250891002477061129407617577181024373862179341426536506210936625472056131444705680977071893996266999753191303909908015790914849456573644800000000000 + (109904231720091812454766171154183994926105939714604714420701253154761723477462717710738951707902591325016627855826390030662033004727027216933837 : Int) * 2405821017711623939645221865091073828010209041066552559702764688611701804106785285140423579308978912474250166094998704892001096825146484375) * (1761338460429297955821572201120893159660328816630362163427869529932934726360484044966363727012305703607513137676942987191203188751647701330224468511948800000000000 : Int) = (-169237009549560178067580647870276375896090053014324905500655470492907062779838542192868727278210448402866502484400126430312918640294371899289780287963591935095301 : Int) * 2405821017711623939645221865091073828010209041066552559702764688611701804106785285140423579308978912474250166094998704892001096825146484375 * 7624841820040250891002477061129407617577181024373862179341426536506210936625472056131444705680977071893996266999753191303909908015790914849456573644800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P02LogY) * q11EdgeS000G017082P02LogP6) / ((1 : Rat) - (q11EdgeS000G017082P02LogY ^ 2))))) = N3.frac (-169237009549560178067580647870276375896090053014324905500655470492907062779838542192868727278210448402866502484400126430312918640294371899289780287963591935095301) (1761338460429297955821572201120893159660328816630362163427869529932934726360484044966363727012305703607513137676942987191203188751647701330224468511948800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1761338460429297955821572201120893159660328816630362163427869529932934726360484044966363727012305703607513137676942987191203188751647701330224468511948800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998782527459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1761338460429297955821572201120893159660328816630362163427869529932934726360484044966363727012305703607513137676942987191203188751647701330224468511948800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-169237009549560178067580647870276375896090053014324905500655470492907062779838542192868727278210448402866502484400126430312918640294371899289780287963591935095301 : Int) * 998782527459 + (1 : Int) * 1761338460429297955821572201120893159660328816630362163427869529932934726360484044966363727012305703607513137676942987191203188751647701330224468511948800000000000) * (1761338460429297955821572201120893159660328816630362163427869529932934726360484044966363727012305703607513137676942987191203188751647701330224468511948800000000000 : Int) = (-169237009547796692612032767493985917314205417510909374563396059002195431962836578179378749031149600779917070726195445742440818379315427912454984156840391935095301 : Int) * 1761338460429297955821572201120893159660328816630362163427869529932934726360484044966363727012305703607513137676942987191203188751647701330224468511948800000000000 * 998782527459 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P02LogY) * q11EdgeS000G017082P02LogP6) / ((1 : Rat) - (q11EdgeS000G017082P02LogY ^ 2))))) + ((q11EdgeS000G017082P02LogUp - q11EdgeS000G017082P02LogDown) / q11EdgeS000G017082P02LogDown)) = N3.frac (-169237009547796692612032767493985917314205417510909374563396059002195431962836578179378749031149600779917070726195445742440818379315427912454984156840391935095301) (1761338460429297955821572201120893159660328816630362163427869529932934726360484044966363727012305703607513137676942987191203188751647701330224468511948800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G017082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1761338460429297955821572201120893159660328816630362163427869529932934726360484044966363727012305703607513137676942987191203188751647701330224468511948800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17200570902629862849820041026571222262307898599905880502225288378251315687114102001624645771604547886792120485126396359289093640152809583302973325312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-169237009547796692612032767493985917314205417510909374563396059002195431962836578179378749031149600779917070726195445742440818379315427912454984156840391935095301 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1761338460429297955821572201120893159660328816630362163427869529932934726360484044966363727012305703607513137676942987191203188751647701330224468511948800000000000) * (17200570902629862849820041026571222262307898599905880502225288378251315687114102001624645771604547886792120485126396359289093640152809583302973325312000000000000000000000 : Int) = (22192349278993443952468319601784611613254097950686336790717554576442575511372153090907367915707763396244965326772308641155353058353087711475575709303064477991291373948707 : Int) * 1761338460429297955821572201120893159660328816630362163427869529932934726360484044966363727012305703607513137676942987191203188751647701330224468511948800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P02LogY) * q11EdgeS000G017082P02LogP6) / ((1 : Rat) - (q11EdgeS000G017082P02LogY ^ 2))))) + ((q11EdgeS000G017082P02LogUp - q11EdgeS000G017082P02LogDown) / q11EdgeS000G017082P02LogDown)) + ((q11EdgeS000G017082P02LogK : Rat) * L2.hi)) = N3.frac (22192349278993443952468319601784611613254097950686336790717554576442575511372153090907367915707763396244965326772308641155353058353087711475575709303064477991291373948707) (17200570902629862849820041026571222262307898599905880502225288378251315687114102001624645771604547886792120485126396359289093640152809583302973325312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17200570902629862849820041026571222262307898599905880502225288378251315687114102001624645771604547886792120485126396359289093640152809583302973325312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418600941679 : Int) * 17200570902629862849820041026571222262307898599905880502225288378251315687114102001624645771604547886792120485126396359289093640152809583302973325312000000000000000000000 ≤ (22192349278976221918925100734796658404313679463004081193866732142152044090397185702496507619930835680675845714826737505874403879367491772734594745508991532423975524954333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13555240534619053160697804620370744805391143173240536836722244457560916696107880652323488793528462997048264264130714701814380006528569014066538980838012411722784894353408 rfl
  have hInt115 : (22192349278976221918925100734796658404313679463004081193866732142152044090397185702496507619930835680675845714826737505874403879367491772734594745508991532423975524954333 : Int) * 1099511627776 < ((1418600941679 : Int)+1) * 17200570902629862849820041026571222262307898599905880502225288378251315687114102001624645771604547886792120485126396359289093640152809583302973325312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3645330368010809689122236406200477456916755426665343665503043920690398991006221349301156978076084889743856220995681657474713633624240569236434344473987588277215105646591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P02LogY) * q11EdgeS000G017082P02LogP6) / ((1 : Rat) - (q11EdgeS000G017082P02LogY ^ 2))))) + ((q11EdgeS000G017082P02LogK : Rat) * L2.lo))) = N3.frac (1418600941679) 1099511627776 := root129_rdn_cert (1418600941679 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17200570902629862849820041026571222262307898599905880502225288378251315687114102001624645771604547886792120485126396359289093640152809583302973325312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418600941681 : Int)-1) * 17200570902629862849820041026571222262307898599905880502225288378251315687114102001624645771604547886792120485126396359289093640152809583302973325312000000000000000000000 < (22192349278993443952468319601784611613254097950686336790717554576442575511372153090907367915707763396244965326772308641155353058353087711475575709303064477991291373948707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15290495766706639599436626538401690133244301338068850505617958459570303189134420336917454151615757879776517045761053211308649428886518971014030897128505322650354300485631 rfl
  have hInt119 : (22192349278993443952468319601784611613254097950686336790717554576442575511372153090907367915707763396244965326772308641155353058353087711475575709303064477991291373948707 : Int) * 1099511627776 ≤ (1418600941681 : Int) * 17200570902629862849820041026571222262307898599905880502225288378251315687114102001624645771604547886792120485126396359289093640152809583302973325312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1910075135923223250383414488169532129063597261837029996607329918681012497979681664707191619988790007015603439365343147980444211266290612288942428183494677349645699514368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P02LogY) * q11EdgeS000G017082P02LogP6) / ((1 : Rat) - (q11EdgeS000G017082P02LogY ^ 2))))) + ((q11EdgeS000G017082P02LogUp - q11EdgeS000G017082P02LogDown) / q11EdgeS000G017082P02LogDown)) + ((q11EdgeS000G017082P02LogK : Rat) * L2.hi))) = N3.frac (1418600941681) 1099511627776 := root129_rup_cert (1418600941681 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G017082P02LogPositive.lo = N3.frac (1418600941679) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G017082P02LogPositive.hi = N3.frac (1418600941681) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418600941679 : Int) * 1099511627776 = (1418600941679 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P02LogY) * q11EdgeS000G017082P02LogP6) / ((1 : Rat) - (q11EdgeS000G017082P02LogY ^ 2))))) + ((q11EdgeS000G017082P02LogK : Rat) * L2.lo))) = q11EdgeS000G017082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418600941681 : Int) * 1099511627776 = (1418600941681 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G017082P02LogY * q11EdgeS000G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P02LogY) * q11EdgeS000G017082P02LogP6) / ((1 : Rat) - (q11EdgeS000G017082P02LogY ^ 2))))) + ((q11EdgeS000G017082P02LogUp - q11EdgeS000G017082P02LogDown) / q11EdgeS000G017082P02LogDown)) + ((q11EdgeS000G017082P02LogK : Rat) * L2.hi))) = q11EdgeS000G017082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G017082P02LogValue : QI := ⟨((1418600941679 : Rat) / 1099511627776), ((1418600941681 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G017082P02LogValue_exact : logI q11EdgeS000G017082P02LogArgument = q11EdgeS000G017082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082P02LogArgument q11EdgeS000G017082P02LogK q11EdgeS000G017082P02LogPositive q11EdgeS000G017082P02LogValue q11EdgeS000G017082P02LogK_exact q11EdgeS000G017082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P02LogArgument = N3.frac (5679467462999447696088688307886869296630121) (1563063115207179488583807040719528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563063115207179488583807040719528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563063115207179488583807040719528024999999 rfl
  have hInt7 : (0 : Int) * 1563063115207179488583807040719528025000000 < (5679467462999447696088688307886869296630121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5679467462999447696088688307886869296630120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P02LogPositive.lo = N3.frac (1418600941679) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G017082P02LogPositive.hi = N3.frac (1418600941681) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G017082P02LogValue.lo = N3.frac (1418600941679) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G017082P02LogValue.hi = N3.frac (1418600941681) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418600941679 : Int) * 1099511627776 = (1418600941679 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G017082P02LogPositive.lo = q11EdgeS000G017082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418600941681 : Int) * 1099511627776 = (1418600941681 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G017082P02LogPositive.hi = q11EdgeS000G017082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082P02AtanMagnitude : Rat := ((2382853558189905834989 : Rat) / 38423732525000000000)
def q11EdgeS000G017082P02AtanReduced : Rat := ((38423732525000000000 : Rat) / 2382853558189905834989)
def q11EdgeS000G017082P02AtanRatio : Rat := ((38423732525000000000 : Rat) / 2382853558189905834989)
def q11EdgeS000G017082P02AtanDown : Rat := ((17729726003 : Rat) / 1099511627776)
def q11EdgeS000G017082P02AtanUp : Rat := ((4432431501 : Rat) / 274877906944)
def q11EdgeS000G017082P02AtanIndex : Nat := 0
theorem q11EdgeS000G017082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082P02AtanArgument = q11EdgeS000G017082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082P02AtanArgument = N3.frac (2382853558189905834989) (38423732525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (0 : Int) * 38423732525000000000 ≤ (2382853558189905834989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382853558189905834989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082P02AtanMagnitude = N3.frac (2382853558189905834989) (38423732525000000000) := rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382853558189905834989 : Int) * 38423732525000000000 = (2382853558189905834989 : Int) * 38423732525000000000 := rfl
  have hBridge11 : q11EdgeS000G017082P02AtanArgument = q11EdgeS000G017082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082P02AtanMagnitude = q11EdgeS000G017082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G017082P02AtanMagnitude = N3.frac (2382853558189905834989) (38423732525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (1 : Int) * 38423732525000000000 < (2382853558189905834989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2344429825664905834988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2382853558189905834989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382853558189905834989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 38423732525000000000 * (2382853558189905834989 : Int) = (38423732525000000000 : Int) * 1 * (2382853558189905834989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082P02AtanMagnitude) = N3.frac (38423732525000000000) (2382853558189905834989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082P02AtanReduced = N3.frac (38423732525000000000) (2382853558189905834989) := rfl
  have hInt14 : (2382853558189905834989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2382853558189905834989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (38423732525000000000 : Int) * 2382853558189905834989 = (38423732525000000000 : Int) * 2382853558189905834989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082P02AtanMagnitude) = q11EdgeS000G017082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082P02AtanIndex_exact : atIdx q11EdgeS000G017082P02AtanReduced = q11EdgeS000G017082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G017082P02AtanReduced = N3.frac (38423732525000000000) (2382853558189905834989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2382853558189905834989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382853558189905834988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (38423732525000000000 : Int) * 8 < (1 : Int) * 2382853558189905834989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2075463697989905834988 rfl
  have hBridge13 : q11EdgeS000G017082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082P02AtanIndex]
theorem q11EdgeS000G017082P02AtanRatio_exact : (q11EdgeS000G017082P02AtanReduced - (q11EdgeS000G017082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082P02AtanReduced * ((q11EdgeS000G017082P02AtanIndex : Rat) / 4)) = q11EdgeS000G017082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G017082P02AtanReduced = N3.frac (38423732525000000000) (2382853558189905834989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2382853558189905834989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2382853558189905834989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((38423732525000000000 : Int) * 1 - (0 : Int) * 2382853558189905834989) * (2382853558189905834989 : Int) = (38423732525000000000 : Int) * 2382853558189905834989 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082P02AtanReduced - ((q11EdgeS000G017082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (38423732525000000000) (2382853558189905834989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2382853558189905834989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38423732525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2382853558189905834989 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082P02AtanReduced * ((q11EdgeS000G017082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082P02AtanReduced * ((q11EdgeS000G017082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2382853558189905834989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2382853558189905834989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38423732525000000000 : Int) * 1 * (2382853558189905834989 : Int) = (38423732525000000000 : Int) * 2382853558189905834989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P02AtanReduced - ((q11EdgeS000G017082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P02AtanReduced * ((q11EdgeS000G017082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38423732525000000000) (2382853558189905834989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082P02AtanRatio = N3.frac (38423732525000000000) (2382853558189905834989) := rfl
  have hInt35 : (2382853558189905834989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2382853558189905834989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38423732525000000000 : Int) * 2382853558189905834989 = (38423732525000000000 : Int) * 2382853558189905834989 := rfl
  have hBridge38 : ((q11EdgeS000G017082P02AtanReduced - ((q11EdgeS000G017082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P02AtanReduced * ((q11EdgeS000G017082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082P02AtanDown_exact : rdn q11EdgeS000G017082P02AtanRatio = q11EdgeS000G017082P02AtanDown := by
  have hBridge1 : q11EdgeS000G017082P02AtanRatio = N3.frac (38423732525000000000) (2382853558189905834989) := rfl
  have hInt2 : 0 < (2382853558189905834989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17729726003 : Int) * 2382853558189905834989 ≤ (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1811737519674099481033 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 < ((17729726003 : Int)+1) * 2382853558189905834989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 571116038515806353955 rfl
  have hBridge5 : (rdn q11EdgeS000G017082P02AtanRatio) = N3.frac (17729726003) 1099511627776 := root129_rdn_cert (17729726003 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P02AtanDown = N3.frac (17729726003) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17729726003 : Int) * 1099511627776 = (17729726003 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082P02AtanRatio) = q11EdgeS000G017082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082P02AtanUp_exact : rup q11EdgeS000G017082P02AtanRatio = q11EdgeS000G017082P02AtanUp := by
  have hBridge1 : q11EdgeS000G017082P02AtanRatio = N3.frac (38423732525000000000) (2382853558189905834989) := rfl
  have hInt2 : 0 < (2382853558189905834989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17729726004 : Int)-1) * 2382853558189905834989 < (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1811737519674099481032 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 ≤ (17729726004 : Int) * 2382853558189905834989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 571116038515806353956 rfl
  have hBridge5 : (rup q11EdgeS000G017082P02AtanRatio) = N3.frac (17729726004) 1099511627776 := root129_rup_cert (17729726004 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P02AtanUp = N3.frac (4432431501) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17729726004 : Int) * 274877906944 = (4432431501 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082P02AtanRatio) = q11EdgeS000G017082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082P02AtanH0 : Rat := ((813338222132745668514825362590962477071022710009771163588246842871476362226154108298669224475601735612948186635481164133543 : Rat) / (315 * 2 ^ 400))
def q11EdgeS000G017082P02AtanH1 : Rat := ((224243655300052521385682346812949970479236157952026857313766585153784423071175527299847772289792433 : Rat) / (315 * 2 ^ 320))
def q11EdgeS000G017082P02AtanH2 : Rat := ((111290695672582842161366940271758842566576792378221866580308589910473977783 : Rat) / (315 * 2 ^ 240))
def q11EdgeS000G017082P02AtanH3 : Rat := ((13150855178758623014652455179087060760414413961069 : Rat) / (63 * 2 ^ 160))
def q11EdgeS000G017082P02AtanH4 : Rat := ((1208668629736695257505805 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G017082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P02AtanP1 : Rat := ((314343184141454356009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G017082P02AtanP2 : Rat := ((98811637416188281337086520145920914408081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G017082P02AtanP3 : Rat := ((31060764735635494035889276074179012002783704525743507280508729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G017082P02AtanP4 : Rat := ((9763739688868259931480821254821728699631450400175074284890681597930501178598102561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G017082P02AtanP5 : Rat := ((3069165022927141693329676922823575588161576664635586820148450419246629115596606326740504315195588639049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G017082P02AtanP6 : Rat := ((964771105962497481703908753968728240693420393967779792088008355760027437297539272832941633979293989514766935830353045195441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G017082P02AtanH6_exact : hsum (-q11EdgeS000G017082P02AtanDown ^ 2) 6 0 = q11EdgeS000G017082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G017082P02AtanDown = N3.frac (17729726003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17729726003 : Int) * (17729726003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (314343184141454356009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P02AtanDown ^ 2) = (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) := pow_two q11EdgeS000G017082P02AtanDown
  have hBridge8 : (q11EdgeS000G017082P02AtanDown ^ 2) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P02AtanDown ^ 2)) = N3.frac (-314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082P02AtanH5_exact : hsum (-q11EdgeS000G017082P02AtanDown ^ 2) 5 1 = q11EdgeS000G017082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G017082P02AtanDown = N3.frac (17729726003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17729726003 : Int) * (17729726003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (314343184141454356009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P02AtanDown ^ 2) = (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) := pow_two q11EdgeS000G017082P02AtanDown
  have hBridge8 : (q11EdgeS000G017082P02AtanDown ^ 2) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P02AtanDown ^ 2)) = N3.frac (-314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-314343184141454356009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH6)) = q11EdgeS000G017082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P02AtanDown ^ 2) 5 0 q11EdgeS000G017082P02AtanH6 q11EdgeS000G017082P02AtanH5 q11EdgeS000G017082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_62f1fd7a11ec148e : q11EdgeS000G017082P02AtanH4 = N3.frac (1208668629736695257505805) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P02AtanH4_exact : hsum (-q11EdgeS000G017082P02AtanDown ^ 2) 4 2 = q11EdgeS000G017082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G017082P02AtanDown = N3.frac (17729726003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17729726003 : Int) * (17729726003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (314343184141454356009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P02AtanDown ^ 2) = (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) := pow_two q11EdgeS000G017082P02AtanDown
  have hBridge8 : (q11EdgeS000G017082P02AtanDown ^ 2) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P02AtanDown ^ 2)) = N3.frac (-314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P02AtanH4 = N3.frac (1208668629736695257505805) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62f1fd7a11ec148e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-314343184141454356009 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-28576653103768577819 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH5) = N3.frac (-28576653103768577819) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-28576653103768577819 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208668629736695257505805 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH5)) = N3.frac (1208668629736695257505805) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208668629736695257505805 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208668629736695257505805 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH5)) = q11EdgeS000G017082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P02AtanDown ^ 2) 4 1 q11EdgeS000G017082P02AtanH5 q11EdgeS000G017082P02AtanH4 q11EdgeS000G017082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6d801d61d52f747c : q11EdgeS000G017082P02AtanH3 = N3.frac (13150855178758623014652455179087060760414413961069) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P02AtanH3_exact : hsum (-q11EdgeS000G017082P02AtanDown ^ 2) 3 3 = q11EdgeS000G017082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G017082P02AtanDown = N3.frac (17729726003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17729726003 : Int) * (17729726003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (314343184141454356009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P02AtanDown ^ 2) = (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) := pow_two q11EdgeS000G017082P02AtanDown
  have hBridge8 : (q11EdgeS000G017082P02AtanDown ^ 2) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P02AtanDown ^ 2)) = N3.frac (-314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P02AtanH3 = N3.frac (13150855178758623014652455179087060760414413961069) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d801d61d52f747c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P02AtanH4 = N3.frac (1208668629736695257505805) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62f1fd7a11ec148e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-314343184141454356009 : Int) * (1208668629736695257505805 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-379936745643321311529759337069488069854132245 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH4) = N3.frac (-379936745643321311529759337069488069854132245) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-379936745643321311529759337069488069854132245 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13150855178758623014652455179087060760414413961069 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH4)) = N3.frac (13150855178758623014652455179087060760414413961069) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13150855178758623014652455179087060760414413961069 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13150855178758623014652455179087060760414413961069 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH4)) = q11EdgeS000G017082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P02AtanDown ^ 2) 3 2 q11EdgeS000G017082P02AtanH4 q11EdgeS000G017082P02AtanH3 q11EdgeS000G017082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_da4b0b7c3dca6ae6 : q11EdgeS000G017082P02AtanH2 = N3.frac (111290695672582842161366940271758842566576792378221866580308589910473977783) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P02AtanH2_exact : hsum (-q11EdgeS000G017082P02AtanDown ^ 2) 2 4 = q11EdgeS000G017082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G017082P02AtanDown = N3.frac (17729726003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17729726003 : Int) * (17729726003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (314343184141454356009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P02AtanDown ^ 2) = (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) := pow_two q11EdgeS000G017082P02AtanDown
  have hBridge8 : (q11EdgeS000G017082P02AtanDown ^ 2) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P02AtanDown ^ 2)) = N3.frac (-314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P02AtanH2 = N3.frac (111290695672582842161366940271758842566576792378221866580308589910473977783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da4b0b7c3dca6ae6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P02AtanH3 = N3.frac (13150855178758623014652455179087060760414413961069) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d801d61d52f747c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-314343184141454356009 : Int) * (13150855178758623014652455179087060760414413961069 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-4133881691074120476160455009004786110938624988425556270520154192213621 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH3) = N3.frac (-4133881691074120476160455009004786110938624988425556270520154192213621) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-4133881691074120476160455009004786110938624988425556270520154192213621 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111290695672582842161366940271758842566576792378221866580308589910473977783 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH3)) = N3.frac (111290695672582842161366940271758842566576792378221866580308589910473977783) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111290695672582842161366940271758842566576792378221866580308589910473977783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111290695672582842161366940271758842566576792378221866580308589910473977783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH3)) = q11EdgeS000G017082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P02AtanDown ^ 2) 2 3 q11EdgeS000G017082P02AtanH3 q11EdgeS000G017082P02AtanH2 q11EdgeS000G017082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e1a6b077709fcb43 : q11EdgeS000G017082P02AtanH1 = N3.frac (224243655300052521385682346812949970479236157952026857313766585153784423071175527299847772289792433) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P02AtanH1_exact : hsum (-q11EdgeS000G017082P02AtanDown ^ 2) 1 5 = q11EdgeS000G017082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G017082P02AtanDown = N3.frac (17729726003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17729726003 : Int) * (17729726003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (314343184141454356009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P02AtanDown ^ 2) = (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) := pow_two q11EdgeS000G017082P02AtanDown
  have hBridge8 : (q11EdgeS000G017082P02AtanDown ^ 2) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P02AtanDown ^ 2)) = N3.frac (-314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P02AtanH1 = N3.frac (224243655300052521385682346812949970479236157952026857313766585153784423071175527299847772289792433) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e1a6b077709fcb43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P02AtanH2 = N3.frac (111290695672582842161366940271758842566576792378221866580308589910473977783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da4b0b7c3dca6ae6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-314343184141454356009 : Int) * (111290695672582842161366940271758842566576792378221866580308589910473977783 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-34983471643037265794932334853001554047816895421683530672783667548648135791730452563246838548047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH2) = N3.frac (-34983471643037265794932334853001554047816895421683530672783667548648135791730452563246838548047) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-34983471643037265794932334853001554047816895421683530672783667548648135791730452563246838548047 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224243655300052521385682346812949970479236157952026857313766585153784423071175527299847772289792433 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH2)) = N3.frac (224243655300052521385682346812949970479236157952026857313766585153784423071175527299847772289792433) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224243655300052521385682346812949970479236157952026857313766585153784423071175527299847772289792433 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224243655300052521385682346812949970479236157952026857313766585153784423071175527299847772289792433 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH2)) = q11EdgeS000G017082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P02AtanDown ^ 2) 1 4 q11EdgeS000G017082P02AtanH2 q11EdgeS000G017082P02AtanH1 q11EdgeS000G017082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2a270e54c80c1faa : q11EdgeS000G017082P02AtanH0 = N3.frac (813338222132745668514825362590962477071022710009771163588246842871476362226154108298669224475601735612948186635481164133543) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P02AtanH0_exact : hsum (-q11EdgeS000G017082P02AtanDown ^ 2) 0 6 = q11EdgeS000G017082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G017082P02AtanDown = N3.frac (17729726003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17729726003 : Int) * (17729726003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (314343184141454356009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P02AtanDown ^ 2) = (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) := pow_two q11EdgeS000G017082P02AtanDown
  have hBridge8 : (q11EdgeS000G017082P02AtanDown ^ 2) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P02AtanDown ^ 2)) = N3.frac (-314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P02AtanH0 = N3.frac (813338222132745668514825362590962477071022710009771163588246842871476362226154108298669224475601735612948186635481164133543) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2a270e54c80c1faa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P02AtanH1 = N3.frac (224243655300052521385682346812949970479236157952026857313766585153784423071175527299847772289792433) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e1a6b077709fcb43
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-314343184141454356009 : Int) * (224243655300052521385682346812949970479236157952026857313766585153784423071175527299847772289792433 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-70489464630537226789176589986263342834614731434242953410854438827638709150868009669061807641681289361312535934296279897 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH1) = N3.frac (-70489464630537226789176589986263342834614731434242953410854438827638709150868009669061807641681289361312535934296279897) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-70489464630537226789176589986263342834614731434242953410854438827638709150868009669061807641681289361312535934296279897 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813338222132745668514825362590962477071022710009771163588246842871476362226154108298669224475601735612948186635481164133543 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH1)) = N3.frac (813338222132745668514825362590962477071022710009771163588246842871476362226154108298669224475601735612948186635481164133543) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813338222132745668514825362590962477071022710009771163588246842871476362226154108298669224475601735612948186635481164133543 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813338222132745668514825362590962477071022710009771163588246842871476362226154108298669224475601735612948186635481164133543 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P02AtanDown ^ 2)) * q11EdgeS000G017082P02AtanH1)) = q11EdgeS000G017082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P02AtanDown ^ 2) 0 5 q11EdgeS000G017082P02AtanH1 q11EdgeS000G017082P02AtanH0 q11EdgeS000G017082P02AtanH1_exact hBridge33
theorem q11EdgeS000G017082P02AtanP0_exact : (q11EdgeS000G017082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G017082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_826cd91214a49263 : q11EdgeS000G017082P02AtanP1 = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P02AtanP1_exact : (q11EdgeS000G017082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G017082P02AtanP1 = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_826cd91214a49263
  have hBridge2 : q11EdgeS000G017082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P02AtanDown = N3.frac (17729726003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17729726003 : Int) * (17729726003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (314343184141454356009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P02AtanDown ^ 2) = (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) := pow_two q11EdgeS000G017082P02AtanDown
  have hBridge10 : (q11EdgeS000G017082P02AtanDown ^ 2) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (314343184141454356009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (314343184141454356009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P02AtanP0 * (q11EdgeS000G017082P02AtanDown ^ 2)) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (314343184141454356009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (314343184141454356009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P02AtanP0 * (q11EdgeS000G017082P02AtanDown ^ 2)) = q11EdgeS000G017082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P02AtanDown ^ 2) 0 q11EdgeS000G017082P02AtanP0 q11EdgeS000G017082P02AtanP1 q11EdgeS000G017082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b3170e32f52c2037 : q11EdgeS000G017082P02AtanP2 = N3.frac (98811637416188281337086520145920914408081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P02AtanP2_exact : (q11EdgeS000G017082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G017082P02AtanP2 = N3.frac (98811637416188281337086520145920914408081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3170e32f52c2037
  have hBridge2 : q11EdgeS000G017082P02AtanP1 = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_826cd91214a49263
  have hBridge3 : q11EdgeS000G017082P02AtanDown = N3.frac (17729726003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17729726003 : Int) * (17729726003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (314343184141454356009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P02AtanDown ^ 2) = (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) := pow_two q11EdgeS000G017082P02AtanDown
  have hBridge10 : (q11EdgeS000G017082P02AtanDown ^ 2) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (314343184141454356009 : Int) * (314343184141454356009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (98811637416188281337086520145920914408081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P02AtanP1 * (q11EdgeS000G017082P02AtanDown ^ 2)) = N3.frac (98811637416188281337086520145920914408081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98811637416188281337086520145920914408081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (98811637416188281337086520145920914408081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P02AtanP1 * (q11EdgeS000G017082P02AtanDown ^ 2)) = q11EdgeS000G017082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P02AtanDown ^ 2) 1 q11EdgeS000G017082P02AtanP1 q11EdgeS000G017082P02AtanP2 q11EdgeS000G017082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_80d418bf6cc75fd6 : q11EdgeS000G017082P02AtanP3 = N3.frac (31060764735635494035889276074179012002783704525743507280508729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P02AtanP3_exact : (q11EdgeS000G017082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G017082P02AtanP3 = N3.frac (31060764735635494035889276074179012002783704525743507280508729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80d418bf6cc75fd6
  have hBridge2 : q11EdgeS000G017082P02AtanP2 = N3.frac (98811637416188281337086520145920914408081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3170e32f52c2037
  have hBridge3 : q11EdgeS000G017082P02AtanDown = N3.frac (17729726003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17729726003 : Int) * (17729726003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (314343184141454356009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P02AtanDown ^ 2) = (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) := pow_two q11EdgeS000G017082P02AtanDown
  have hBridge10 : (q11EdgeS000G017082P02AtanDown ^ 2) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98811637416188281337086520145920914408081 : Int) * (314343184141454356009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (31060764735635494035889276074179012002783704525743507280508729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P02AtanP2 * (q11EdgeS000G017082P02AtanDown ^ 2)) = N3.frac (31060764735635494035889276074179012002783704525743507280508729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31060764735635494035889276074179012002783704525743507280508729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (31060764735635494035889276074179012002783704525743507280508729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P02AtanP2 * (q11EdgeS000G017082P02AtanDown ^ 2)) = q11EdgeS000G017082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P02AtanDown ^ 2) 2 q11EdgeS000G017082P02AtanP2 q11EdgeS000G017082P02AtanP3 q11EdgeS000G017082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b2b841e67d1dbb40 : q11EdgeS000G017082P02AtanP4 = N3.frac (9763739688868259931480821254821728699631450400175074284890681597930501178598102561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P02AtanP4_exact : (q11EdgeS000G017082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G017082P02AtanP4 = N3.frac (9763739688868259931480821254821728699631450400175074284890681597930501178598102561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2b841e67d1dbb40
  have hBridge2 : q11EdgeS000G017082P02AtanP3 = N3.frac (31060764735635494035889276074179012002783704525743507280508729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80d418bf6cc75fd6
  have hBridge3 : q11EdgeS000G017082P02AtanDown = N3.frac (17729726003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17729726003 : Int) * (17729726003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (314343184141454356009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P02AtanDown ^ 2) = (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) := pow_two q11EdgeS000G017082P02AtanDown
  have hBridge10 : (q11EdgeS000G017082P02AtanDown ^ 2) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31060764735635494035889276074179012002783704525743507280508729 : Int) * (314343184141454356009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9763739688868259931480821254821728699631450400175074284890681597930501178598102561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P02AtanP3 * (q11EdgeS000G017082P02AtanDown ^ 2)) = N3.frac (9763739688868259931480821254821728699631450400175074284890681597930501178598102561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9763739688868259931480821254821728699631450400175074284890681597930501178598102561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9763739688868259931480821254821728699631450400175074284890681597930501178598102561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P02AtanP3 * (q11EdgeS000G017082P02AtanDown ^ 2)) = q11EdgeS000G017082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P02AtanDown ^ 2) 3 q11EdgeS000G017082P02AtanP3 q11EdgeS000G017082P02AtanP4 q11EdgeS000G017082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2b4872c31a9560a1 : q11EdgeS000G017082P02AtanP5 = N3.frac (3069165022927141693329676922823575588161576664635586820148450419246629115596606326740504315195588639049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P02AtanP5_exact : (q11EdgeS000G017082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G017082P02AtanP5 = N3.frac (3069165022927141693329676922823575588161576664635586820148450419246629115596606326740504315195588639049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b4872c31a9560a1
  have hBridge2 : q11EdgeS000G017082P02AtanP4 = N3.frac (9763739688868259931480821254821728699631450400175074284890681597930501178598102561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2b841e67d1dbb40
  have hBridge3 : q11EdgeS000G017082P02AtanDown = N3.frac (17729726003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17729726003 : Int) * (17729726003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (314343184141454356009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P02AtanDown ^ 2) = (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) := pow_two q11EdgeS000G017082P02AtanDown
  have hBridge10 : (q11EdgeS000G017082P02AtanDown ^ 2) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9763739688868259931480821254821728699631450400175074284890681597930501178598102561 : Int) * (314343184141454356009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3069165022927141693329676922823575588161576664635586820148450419246629115596606326740504315195588639049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P02AtanP4 * (q11EdgeS000G017082P02AtanDown ^ 2)) = N3.frac (3069165022927141693329676922823575588161576664635586820148450419246629115596606326740504315195588639049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3069165022927141693329676922823575588161576664635586820148450419246629115596606326740504315195588639049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3069165022927141693329676922823575588161576664635586820148450419246629115596606326740504315195588639049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P02AtanP4 * (q11EdgeS000G017082P02AtanDown ^ 2)) = q11EdgeS000G017082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P02AtanDown ^ 2) 4 q11EdgeS000G017082P02AtanP4 q11EdgeS000G017082P02AtanP5 q11EdgeS000G017082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4247cd77a96aa562 : q11EdgeS000G017082P02AtanP6 = N3.frac (964771105962497481703908753968728240693420393967779792088008355760027437297539272832941633979293989514766935830353045195441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P02AtanP6_exact : (q11EdgeS000G017082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G017082P02AtanP6 = N3.frac (964771105962497481703908753968728240693420393967779792088008355760027437297539272832941633979293989514766935830353045195441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4247cd77a96aa562
  have hBridge2 : q11EdgeS000G017082P02AtanP5 = N3.frac (3069165022927141693329676922823575588161576664635586820148450419246629115596606326740504315195588639049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b4872c31a9560a1
  have hBridge3 : q11EdgeS000G017082P02AtanDown = N3.frac (17729726003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17729726003 : Int) * (17729726003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (314343184141454356009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P02AtanDown ^ 2) = (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanDown) := pow_two q11EdgeS000G017082P02AtanDown
  have hBridge10 : (q11EdgeS000G017082P02AtanDown ^ 2) = N3.frac (314343184141454356009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3069165022927141693329676922823575588161576664635586820148450419246629115596606326740504315195588639049 : Int) * (314343184141454356009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (964771105962497481703908753968728240693420393967779792088008355760027437297539272832941633979293989514766935830353045195441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P02AtanP5 * (q11EdgeS000G017082P02AtanDown ^ 2)) = N3.frac (964771105962497481703908753968728240693420393967779792088008355760027437297539272832941633979293989514766935830353045195441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (964771105962497481703908753968728240693420393967779792088008355760027437297539272832941633979293989514766935830353045195441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (964771105962497481703908753968728240693420393967779792088008355760027437297539272832941633979293989514766935830353045195441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P02AtanP5 * (q11EdgeS000G017082P02AtanDown ^ 2)) = q11EdgeS000G017082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P02AtanDown ^ 2) 5 q11EdgeS000G017082P02AtanP5 q11EdgeS000G017082P02AtanP6 q11EdgeS000G017082P02AtanP5_exact hBridge19
def q11EdgeS000G017082P02AtanSeries : QI := ⟨((226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407 : Rat) / (4095 * 2 ^ 520)), ((226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G017082P02AtanShifted : QI := ⟨((226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407 : Rat) / (4095 * 2 ^ 520)), ((226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G017082P02AtanPositive : QI := ⟨((416793259945901497786200729077752720539504081907284159977446963326129297986070391403592736390272287207245943708933289253249589110672258332309947568113273614862964685493031187 : Rat) / (78105926513671875 * 2 ^ 520)), ((416793259946145324850406530668926546437100347009127782548076994037729040870509245853284260637430232407882398933747356846016125909138459936228298305542332669719097700451036909 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS000G017082P02AtanValue : QI := ⟨((1709380636621 : Rat) / 1099511627776), ((1709380636623 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d029a828323406ce : q11EdgeS000G017082P02AtanSeries.lo = N3.frac (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6029dbb8c8cf976e : q11EdgeS000G017082P02AtanSeries.hi = N3.frac (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P02AtanSeries_exact : atser q11EdgeS000G017082P02AtanRatio = q11EdgeS000G017082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082P02AtanRatio q11EdgeS000G017082P02AtanDown q11EdgeS000G017082P02AtanUp q11EdgeS000G017082P02AtanH0 q11EdgeS000G017082P02AtanP6 q11EdgeS000G017082P02AtanSeries
    q11EdgeS000G017082P02AtanDown_exact q11EdgeS000G017082P02AtanUp_exact q11EdgeS000G017082P02AtanH0_exact q11EdgeS000G017082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P02AtanDown = N3.frac (17729726003) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082P02AtanUp = N3.frac (4432431501) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G017082P02AtanH0 = N3.frac (813338222132745668514825362590962477071022710009771163588246842871476362226154108298669224475601735612948186635481164133543) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2a270e54c80c1faa
  have hBridge7 : q11EdgeS000G017082P02AtanP6 = N3.frac (964771105962497481703908753968728240693420393967779792088008355760027437297539272832941633979293989514766935830353045195441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4247cd77a96aa562
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (17729726003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17729726003 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (17729726003 : Int) * (813338222132745668514825362590962477071022710009771163588246842871476362226154108298669224475601735612948186635481164133543 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (14420263826180730996852917622132890882523402619463768183150106835241069646360891460588193839480920130968818608082787478155188291618629 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanH0) = N3.frac (14420263826180730996852917622132890882523402619463768183150106835241069646360891460588193839480920130968818608082787478155188291618629) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17729726003 : Int) * (964771105962497481703908753968728240693420393967779792088008355760027437297539272832941633979293989514766935830353045195441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (17105127364326359944187807781978690537862578309941049723960695409599833283047634093459916762943997009481572694676042782071844514752323 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanP6) = N3.frac (17105127364326359944187807781978690537862578309941049723960695409599833283047634093459916762943997009481572694676042782071844514752323) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17105127364326359944187807781978690537862578309941049723960695409599833283047634093459916762943997009481572694676042782071844514752323 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (17105127364326359944187807781978690537862578309941049723960695409599833283047634093459916762943997009481572694676042782071844514752323 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanP6) / (13 : Rat)) = N3.frac (17105127364326359944187807781978690537862578309941049723960695409599833283047634093459916762943997009481572694676042782071844514752323) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((14420263826180730996852917622132890882523402619463768183150106835241069646360891460588193839480920130968818608082787478155188291618629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (17105127364326359944187807781978690537862578309941049723960695409599833283047634093459916762943997009481572694676042782071844514752323 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanH0) - ((q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanP6) / (13 : Rat))) = N3.frac (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((14420263826180730996852917622132890882523402619463768183150106835241069646360891460588193839480920130968818608082787478155188291618629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (17105127364326359944187807781978690537862578309941049723960695409599833283047634093459916762943997009481572694676042782071844514752323 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (226629380446621473319963910715890572334478958387779562492705811370687836785862875077688011413987909042602175485292333411104427613542208044399030690980945366897 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanH0) + ((q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanP6) / (13 : Rat))) = N3.frac (226629380446621473319963910715890572334478958387779562492705811370687836785862875077688011413987909042602175485292333411104427613542208044399030690980945366897) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4432431501 : Int) * 1099511627776 - (17729726003 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G017082P02AtanUp - q11EdgeS000G017082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((226629380446621473319963910715890572334478958387779562492705811370687836785862875077688011413987909042602175485292333411104427613542208044399030690980945366897 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanH0) + ((q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P02AtanUp - q11EdgeS000G017082P02AtanDown)) = N3.frac (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082P02AtanSeries.lo = N3.frac (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d029a828323406ce
  have hBridge52 : q11EdgeS000G017082P02AtanSeries.hi = N3.frac (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6029dbb8c8cf976e
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanH0) - ((q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanP6) / (13 : Rat))) = q11EdgeS000G017082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanH0) + ((q11EdgeS000G017082P02AtanDown * q11EdgeS000G017082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P02AtanUp - q11EdgeS000G017082P02AtanDown)) = q11EdgeS000G017082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_31668229cd1400ba : q11EdgeS000G017082P02AtanShifted.lo = N3.frac (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b28da43a12ec9b5 : q11EdgeS000G017082P02AtanShifted.hi = N3.frac (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P02AtanShifted_exact : atanS q11EdgeS000G017082P02AtanReduced = q11EdgeS000G017082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082P02AtanReduced q11EdgeS000G017082P02AtanRatio q11EdgeS000G017082P02AtanIndex q11EdgeS000G017082P02AtanSeries q11EdgeS000G017082P02AtanShifted
    q11EdgeS000G017082P02AtanIndex_exact q11EdgeS000G017082P02AtanRatio_exact q11EdgeS000G017082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P02AtanSeries.lo = N3.frac (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d029a828323406ce
  have hBridge5 : q11EdgeS000G017082P02AtanSeries.hi = N3.frac (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6029dbb8c8cf976e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082P02AtanSeries.lo) = N3.frac (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082P02AtanSeries.hi) = N3.frac (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082P02AtanShifted.lo = N3.frac (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31668229cd1400ba
  have hBridge17 : q11EdgeS000G017082P02AtanShifted.hi = N3.frac (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b28da43a12ec9b5
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082P02AtanSeries.lo) = q11EdgeS000G017082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082P02AtanSeries.hi) = q11EdgeS000G017082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fd2be56632a04452 : q11EdgeS000G017082P02AtanPositive.lo = N3.frac (416793259945901497786200729077752720539504081907284159977446963326129297986070391403592736390272287207245943708933289253249589110672258332309947568113273614862964685493031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5311dd65f73354e1 : q11EdgeS000G017082P02AtanPositive.hi = N3.frac (416793259946145324850406530668926546437100347009127782548076994037729040870509245853284260637430232407882398933747356846016125909138459936228298305542332669719097700451036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P02AtanPositive_exact : atanP q11EdgeS000G017082P02AtanMagnitude = q11EdgeS000G017082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082P02AtanMagnitude q11EdgeS000G017082P02AtanReduced q11EdgeS000G017082P02AtanShifted q11EdgeS000G017082P02AtanPositive
    q11EdgeS000G017082P02AtanReduced_exact q11EdgeS000G017082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P02AtanMagnitude = N3.frac (2382853558189905834989) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (1 : Int) * 38423732525000000000 < (2382853558189905834989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2344429825664905834988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082P02AtanShifted.lo = N3.frac (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31668229cd1400ba
  have hBridge24 : q11EdgeS000G017082P02AtanShifted.hi = N3.frac (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b28da43a12ec9b5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (226629380459405033633507898903398212990481974409820071886918868233456084535528772348154951628380562534647175107191824694046587734299067504805716219310203637617 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (416793259945901497786200729077752720539504081907284159977446963326129297986070391403592736390272287207245943708933289253249589110672258332309947568113273614862964685493031187 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P02AtanShifted.hi) = N3.frac (416793259945901497786200729077752720539504081907284159977446963326129297986070391403592736390272287207245943708933289253249589110672258332309947568113273614862964685493031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (226629380446621473319953134485651046727714120068876915917666957946352573924536779839579963519019589033123295737731678692988454222744562137446325428936651403407 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (416793259946145324850406530668926546437100347009127782548076994037729040870509245853284260637430232407882398933747356846016125909138459936228298305542332669719097700451036909 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P02AtanShifted.lo) = N3.frac (416793259946145324850406530668926546437100347009127782548076994037729040870509245853284260637430232407882398933747356846016125909138459936228298305542332669719097700451036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082P02AtanPositive.lo = N3.frac (416793259945901497786200729077752720539504081907284159977446963326129297986070391403592736390272287207245943708933289253249589110672258332309947568113273614862964685493031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd2be56632a04452
  have hBridge46 : q11EdgeS000G017082P02AtanPositive.hi = N3.frac (416793259946145324850406530668926546437100347009127782548076994037729040870509245853284260637430232407882398933747356846016125909138459936228298305542332669719097700451036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5311dd65f73354e1
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (416793259945901497786200729077752720539504081907284159977446963326129297986070391403592736390272287207245943708933289253249589110672258332309947568113273614862964685493031187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (416793259945901497786200729077752720539504081907284159977446963326129297986070391403592736390272287207245943708933289253249589110672258332309947568113273614862964685493031187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P02AtanShifted.hi) = q11EdgeS000G017082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (416793259946145324850406530668926546437100347009127782548076994037729040870509245853284260637430232407882398933747356846016125909138459936228298305542332669719097700451036909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (416793259946145324850406530668926546437100347009127782548076994037729040870509245853284260637430232407882398933747356846016125909138459936228298305542332669719097700451036909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P02AtanShifted.lo) = q11EdgeS000G017082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082P02AtanValue_exact : atanI q11EdgeS000G017082P02AtanArgument = q11EdgeS000G017082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082P02AtanArgument q11EdgeS000G017082P02AtanMagnitude q11EdgeS000G017082P02AtanPositive q11EdgeS000G017082P02AtanValue
    q11EdgeS000G017082P02AtanMagnitude_exact q11EdgeS000G017082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P02AtanArgument = N3.frac (2382853558189905834989) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (0 : Int) * 38423732525000000000 ≤ (2382853558189905834989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382853558189905834989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P02AtanPositive.lo = N3.frac (416793259945901497786200729077752720539504081907284159977446963326129297986070391403592736390272287207245943708933289253249589110672258332309947568113273614862964685493031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd2be56632a04452
  have hBridge10 : q11EdgeS000G017082P02AtanPositive.hi = N3.frac (416793259946145324850406530668926546437100347009127782548076994037729040870509245853284260637430232407882398933747356846016125909138459936228298305542332669719097700451036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5311dd65f73354e1
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1709380636621 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (416793259945901497786200729077752720539504081907284159977446963326129297986070391403592736390272287207245943708933289253249589110672258332309947568113273614862964685493031187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 60975753127182064660916292967626310042487582596760445898994420455788536570264516002420698256494947524137303890846480502767918472160519232191949162307186123646613522703450112 rfl
  have hInt13 : (416793259945901497786200729077752720539504081907284159977446963326129297986070391403592736390272287207245943708933289253249589110672258332309947568113273614862964685493031187 : Int) * 1099511627776 < ((1709380636621 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 207114937659511954493163943202554060524055400974166560359687142591284821355278330042519122304996602946520315539200689312886974838947494458875657247262708276353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS000G017082P02AtanPositive.lo) = N3.frac (1709380636621) 1099511627776 := root129_rdn_cert (1709380636621 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1709380636623 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (416793259946145324850406530668926546437100347009127782548076994037729040870509245853284260637430232407882398933747356846016125909138459936228298305542332669719097700451036909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 60975754601252217681260244029139667262048470263832037220217761261153494965790196020686147018199192495335170327224069110890010805100344649039033481636180496898041201645584383 rfl
  have hInt17 : (416793259946145324850406530668926546437100347009127782548076994037729040870509245853284260637430232407882398933747356846016125909138459936228298305542332669719097700451036909 : Int) * 1099511627776 ≤ (1709380636623 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 207114936185441801472819992141040703304494513307094969038463801785919862959752650024253673543292357975322449102823100704764882506007669042028572927933713903101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS000G017082P02AtanPositive.hi) = N3.frac (1709380636623) 1099511627776 := root129_rup_cert (1709380636623 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082P02AtanValue.lo = N3.frac (1709380636621) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G017082P02AtanValue.hi = N3.frac (1709380636623) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709380636621 : Int) * 1099511627776 = (1709380636621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082P02AtanPositive.lo) = q11EdgeS000G017082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709380636623 : Int) * 1099511627776 = (1709380636623 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082P02AtanPositive.hi) = q11EdgeS000G017082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082P02 : EV := ⟨⟨((-345591834799 : Rat) / 549755813888), ((-691183669595 : Rat) / 1099511627776)⟩, ⟨((1418600941679 : Rat) / 2199023255552), ((1418600941681 : Rat) / 2199023255552)⟩, ⟨((1709380636621 : Rat) / 1099511627776), ((1709380636623 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G017082P02AtU_exact : edge q11EdgeS000G017082P02U q11EdgeS000G017082Y = q11EdgeS000G017082P02 := by
  refine q11Edge082_exact q11EdgeS000G017082P02U q11EdgeS000G017082Y q11EdgeS000G017082P02LogArgument q11EdgeS000G017082P02AtanArgument q11EdgeS000G017082P02LogValue q11EdgeS000G017082P02AtanValue q11EdgeS000G017082P02
    q11EdgeS000G017082P02LogArgument_exact q11EdgeS000G017082P02AtanArgument_exact q11EdgeS000G017082P02LogValue_exact q11EdgeS000G017082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P02U = N3.frac (2382853558189905834989) (1250225225792208805000) := rfl
  have hBridge5 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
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
  have hInt17 : 0 < (1250225225792208805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250225225792208804999 rfl
  have hInt18 : (0 : Int) * 1250225225792208805000 ≤ (2382853558189905834989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382853558189905834989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082P02LogValue.lo = N3.frac (1418600941679) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G017082P02LogValue.hi = N3.frac (1418600941681) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418600941679 : Int) * (2199023255552 : Int) = (1418600941679 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P02LogValue.lo) = N3.frac (1418600941679) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418600941681 : Int) * (2199023255552 : Int) = (1418600941681 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P02LogValue.hi) = N3.frac (1418600941681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082P02AtanValue.lo = N3.frac (1709380636621) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G017082P02AtanValue.hi = N3.frac (1709380636623) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418600941679 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780422313873 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780422313873) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2382853558189905834989 : Int) * (-780422313873 : Int) * (2749274346194817284648059535360000 : Int) = (-1859632087503077561294099503502397 : Int) * 1250225225792208805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1859632087503077561294099503502397) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (1709380636621 : Int) * (4295741165929402007262593024 : Int) = (205252451140436011868828125 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082P02AtanValue.lo) = N3.frac (205252451140436011868828125) (4295741165929402007262593024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1431168321808858555256668160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1859632087503077561294099503502397 : Int) * 4295741165929402007262593024 + (205252451140436011868828125 : Int) * 2749274346194817284648059535360000) * (1431168321808858555256668160000 : Int) = (-899672315863195478239484384957 : Int) * 2749274346194817284648059535360000 * 4295741165929402007262593024 := rfl
  have hBridge57 : ((q11EdgeS000G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P02AtanValue.lo)) = N3.frac (-899672315863195478239484384957) (1431168321808858555256668160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418600941681 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780422313871 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780422313871) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2382853558189905834989 : Int) * (-780422313871 : Int) * (2749274346194817284648059535360000 : Int) = (-1859632087498311854177719691832419 : Int) * 1250225225792208805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1859632087498311854177719691832419) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (38015408548047805374005248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (1709380636623 : Int) * (38015408548047805374005248 : Int) = (1816393372926337700859375 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082P02AtanValue.hi) = N3.frac (1816393372926337700859375) (38015408548047805374005248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (38015408548047805374005248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1859632087498311854177719691832419 : Int) * 38015408548047805374005248 + (1816393372926337700859375 : Int) * 2749274346194817284648059535360000) * (2749274346194817284648059535360000 : Int) = (-1728270518768279111651569691832419 : Int) * 2749274346194817284648059535360000 * 38015408548047805374005248 := rfl
  have hBridge77 : ((q11EdgeS000G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P02AtanValue.hi)) = N3.frac (-1728270518768279111651569691832419) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1431168321808858555256668160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-691183669598 : Int) * 1431168321808858555256668160000 ≤ (-899672315863195478239484384957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 512542558062288728761321914368 rfl
  have hInt80 : (-899672315863195478239484384957 : Int) * 1099511627776 < ((-691183669598 : Int)+1) * 1431168321808858555256668160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 918625763746569826495346245631 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P02AtanValue.lo))) = N3.frac (-691183669598) 1099511627776 := root129_rdn_cert (-691183669598 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749274346194817284648059535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-691183669595 : Int)-1) * 2749274346194817284648059535360000 < (-1728270518768279111651569691832419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 894985313457625418633812016889855 rfl
  have hInt84 : (-1728270518768279111651569691832419 : Int) * 1099511627776 ≤ (-691183669595 : Int) * 2749274346194817284648059535360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1854289032737191866014247518470144 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P02AtanValue.hi))) = N3.frac (-691183669595) 1099511627776 := root129_rup_cert (-691183669595 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082P02.g.lo = N3.frac (-345591834799) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-691183669598 : Int) * 549755813888 = (-345591834799 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P02AtanValue.lo))) = q11EdgeS000G017082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082P02.g.hi = N3.frac (-691183669595) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-691183669595 : Int) * 1099511627776 = (-691183669595 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P02AtanValue.hi))) = q11EdgeS000G017082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082P02.l.lo = N3.frac (1418600941679) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418600941679 : Int) * 2199023255552 = (1418600941679 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P02LogValue.lo) = q11EdgeS000G017082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082P02.l.hi = N3.frac (1418600941681) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418600941681 : Int) * 2199023255552 = (1418600941681 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P02LogValue.hi) = q11EdgeS000G017082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082P02.a.lo = N3.frac (1709380636621) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1709380636621 : Int) * 1099511627776 = (1709380636621 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G017082P02AtanValue.lo = q11EdgeS000G017082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082P02.a.hi = N3.frac (1709380636623) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1709380636623 : Int) * 1099511627776 = (1709380636623 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G017082P02AtanValue.hi = q11EdgeS000G017082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082P02_exact : edge (q11EdgeS000G017082X - pinnedEdge 2) q11EdgeS000G017082Y = q11EdgeS000G017082P02 := by
  rw [q11EdgeS000G017082P02U_exact]
  exact q11EdgeS000G017082P02AtU_exact

end Li2Lean.P0.Q11Data
end
