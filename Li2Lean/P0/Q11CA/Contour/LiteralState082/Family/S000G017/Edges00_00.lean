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
def q11EdgeS000G017082P00U : Rat := ((2695409864637958036239 : Rat) / 1250225225792208805000)
def q11EdgeS000G017082P00LogArgument : Rat := ((7266710721608768006675955578993921237265121 : Rat) / 1563063115207179488583807040719528025000000)
def q11EdgeS000G017082P00AtanArgument : Rat := ((2695409864637958036239 : Rat) / 38423732525000000000)
theorem q11EdgeS000G017082P00U_exact : q11EdgeS000G017082X - pinnedEdge 0 = q11EdgeS000G017082P00U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007966171086010237489 : Int) * 32 - (8 : Int) * 1250225225792208805000) * (1250225225792208805000 : Int) = (2695409864637958036239 : Int) * 1250225225792208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G017082X - pinnedEdge 0) = N3.frac (2695409864637958036239) (1250225225792208805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G017082P00U = N3.frac (2695409864637958036239) (1250225225792208805000) := rfl
  have hInt9 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2695409864637958036239 : Int) * 1250225225792208805000 = (2695409864637958036239 : Int) * 1250225225792208805000 := rfl
  have hBridge12 : (q11EdgeS000G017082X - pinnedEdge 0) = q11EdgeS000G017082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G017082P00LogArgument_exact : q11EdgeS000G017082P00U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082P00LogArgument := by
  have hBridge1 : q11EdgeS000G017082P00U = N3.frac (2695409864637958036239) (1250225225792208805000) := rfl
  have hInt2 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695409864637958036239 : Int) * (2695409864637958036239 : Int) * (1563063115207179488583807040719528025000000 : Int) = (7265234338387615263800330578993921237265121 : Int) * 1250225225792208805000 * 1250225225792208805000 := rfl
  have hBridge6 : (q11EdgeS000G017082P00U * q11EdgeS000G017082P00U) = N3.frac (7265234338387615263800330578993921237265121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P00U ^ 2) = (q11EdgeS000G017082P00U * q11EdgeS000G017082P00U) := pow_two q11EdgeS000G017082P00U
  have hBridge8 : (q11EdgeS000G017082P00U ^ 2) = N3.frac (7265234338387615263800330578993921237265121) (1563063115207179488583807040719528025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7265234338387615263800330578993921237265121 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 1563063115207179488583807040719528025000000) * (1563063115207179488583807040719528025000000 : Int) = (7266710721608768006675955578993921237265121 : Int) * 1563063115207179488583807040719528025000000 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082P00U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (7266710721608768006675955578993921237265121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082P00LogArgument = N3.frac (7266710721608768006675955578993921237265121) (1563063115207179488583807040719528025000000) := rfl
  have hInt23 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7266710721608768006675955578993921237265121 : Int) * 1563063115207179488583807040719528025000000 = (7266710721608768006675955578993921237265121 : Int) * 1563063115207179488583807040719528025000000 := rfl
  have hBridge26 : ((q11EdgeS000G017082P00U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082P00AtanArgument_exact : q11EdgeS000G017082P00U / q11EdgeS000G017082Y = q11EdgeS000G017082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G017082P00U = N3.frac (2695409864637958036239) (1250225225792208805000) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2695409864637958036239 : Int) * 250045045158441761 * (38423732525000000000 : Int) = (2695409864637958036239 : Int) * 1250225225792208805000 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082P00U / q11EdgeS000G017082Y) = N3.frac (2695409864637958036239) (38423732525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082P00AtanArgument = N3.frac (2695409864637958036239) (38423732525000000000) := rfl
  have hInt10 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2695409864637958036239 : Int) * 38423732525000000000 = (2695409864637958036239 : Int) * 38423732525000000000 := rfl
  have hBridge13 : (q11EdgeS000G017082P00U / q11EdgeS000G017082Y) = q11EdgeS000G017082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082P00LogK : Int := 2
def q11EdgeS000G017082P00LogDown : Rat := ((159739089715 : Rat) / 137438953472)
def q11EdgeS000G017082P00LogUp : Rat := ((1277912717721 : Rat) / 1099511627776)
def q11EdgeS000G017082P00LogY : Rat := ((22300136243 : Rat) / 297178043187)
theorem q11EdgeS000G017082P00LogK_exact : logRed q11EdgeS000G017082P00LogArgument = q11EdgeS000G017082P00LogK := by
  have hBridge1 : q11EdgeS000G017082P00LogArgument = N3.frac (7266710721608768006675955578993921237265121) (1563063115207179488583807040719528025000000) := rfl
  have hInt2 : (1563063115207179488583807040719528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (21009762025942657672571280258399164781281 : Int) * 7266710721608768006675955578993921237265121 + (-97674790919834384524820906068398006874663 : Int) * 1563063115207179488583807040719528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082P00LogArgument.num = (7266710721608768006675955578993921237265121 : Int) ∧ q11EdgeS000G017082P00LogArgument.den = (1563063115207179488583807040719528025000000 : Nat) := N3.canonical hInt2 (21009762025942657672571280258399164781281) (-97674790919834384524820906068398006874663) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7266710721608768006675955578993921237265121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7266710721608768006675955578993921237265121 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7266710721608768006675955578993921237265121 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (7266710721608768006675955578993921237265121 : Int) * 1 * (6252252460828717954335228162878112100000000 : Int) = (7266710721608768006675955578993921237265121 : Int) * 1563063115207179488583807040719528025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G017082P00LogArgument / pow2z (2 : Int)) = N3.frac (7266710721608768006675955578993921237265121) (6252252460828717954335228162878112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (7266710721608768006675955578993921237265121 : Int) * 3 ≤ (4 : Int) * 6252252460828717954335228162878112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3208877678488567797313045914530684688204637 rfl
  have hBridge42 : (q11EdgeS000G017082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6252252460828717954335228162878112100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6252252460828717954335228162878112099999999 rfl
  have hInt45 : (2 : Int) * 6252252460828717954335228162878112100000000 ≤ (7266710721608768006675955578993921237265121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9295627243168868111357410411225539511795363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G017082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G017082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7266710721608768006675955578993921237265121 : Int) - (Nat.log2 1563063115207179488583807040719528025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G017082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G017082P00LogDown_exact : rdn (q11EdgeS000G017082P00LogArgument / pow2z q11EdgeS000G017082P00LogK) = q11EdgeS000G017082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G017082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P00LogArgument = N3.frac (7266710721608768006675955578993921237265121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6252252460828717954335228162878112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7266710721608768006675955578993921237265121 : Int) * 1 * (6252252460828717954335228162878112100000000 : Int) = (7266710721608768006675955578993921237265121 : Int) * 1563063115207179488583807040719528025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P00LogArgument / pow2z q11EdgeS000G017082P00LogK) = N3.frac (7266710721608768006675955578993921237265121) (6252252460828717954335228162878112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6252252460828717954335228162878112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277912717720 : Int) * 6252252460828717954335228162878112100000000 ≤ (7266710721608768006675955578993921237265121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4183284006340476060023841180692689179600896 rfl
  have hInt18 : (7266710721608768006675955578993921237265121 : Int) * 1099511627776 < ((1277912717720 : Int)+1) * 6252252460828717954335228162878112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2068968454488241894311386982185422920399103 rfl
  have hBridge19 : (rdn (q11EdgeS000G017082P00LogArgument / pow2z q11EdgeS000G017082P00LogK)) = N3.frac (1277912717720) 1099511627776 := root129_rdn_cert (1277912717720 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P00LogDown = N3.frac (159739089715) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277912717720 : Int) * 137438953472 = (159739089715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G017082P00LogArgument / pow2z q11EdgeS000G017082P00LogK)) = q11EdgeS000G017082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P00LogUp_exact : rup (q11EdgeS000G017082P00LogArgument / pow2z q11EdgeS000G017082P00LogK) = q11EdgeS000G017082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G017082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P00LogArgument = N3.frac (7266710721608768006675955578993921237265121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6252252460828717954335228162878112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7266710721608768006675955578993921237265121 : Int) * 1 * (6252252460828717954335228162878112100000000 : Int) = (7266710721608768006675955578993921237265121 : Int) * 1563063115207179488583807040719528025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P00LogArgument / pow2z q11EdgeS000G017082P00LogK) = N3.frac (7266710721608768006675955578993921237265121) (6252252460828717954335228162878112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6252252460828717954335228162878112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277912717721 : Int)-1) * 6252252460828717954335228162878112100000000 < (7266710721608768006675955578993921237265121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4183284006340476060023841180692689179600895 rfl
  have hInt18 : (7266710721608768006675955578993921237265121 : Int) * 1099511627776 ≤ (1277912717721 : Int) * 6252252460828717954335228162878112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2068968454488241894311386982185422920399104 rfl
  have hBridge19 : (rup (q11EdgeS000G017082P00LogArgument / pow2z q11EdgeS000G017082P00LogK)) = N3.frac (1277912717721) 1099511627776 := root129_rup_cert (1277912717721 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P00LogUp = N3.frac (1277912717721) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277912717721 : Int) * 1099511627776 = (1277912717721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G017082P00LogArgument / pow2z q11EdgeS000G017082P00LogK)) = q11EdgeS000G017082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P00LogY_exact : logCoordinate q11EdgeS000G017082P00LogDown = q11EdgeS000G017082P00LogY := by
  have hBridge1 : q11EdgeS000G017082P00LogDown = N3.frac (159739089715) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((159739089715 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (22300136243 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082P00LogDown - (1 : Rat)) = N3.frac (22300136243) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((159739089715 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (297178043187 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082P00LogDown + (1 : Rat)) = N3.frac (297178043187) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22300136243 : Int) * 137438953472 * (297178043187 : Int) = (22300136243 : Int) * 137438953472 * (297178043187 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082P00LogDown - (1 : Rat)) / (q11EdgeS000G017082P00LogDown + (1 : Rat))) = N3.frac (22300136243) (297178043187) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082P00LogDown = ((q11EdgeS000G017082P00LogDown - (1 : Rat)) / (q11EdgeS000G017082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082P00LogDown = N3.frac (22300136243) (297178043187) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082P00LogY = N3.frac (22300136243) (297178043187) := rfl
  have hInt23 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22300136243 : Int) * 297178043187 = (22300136243 : Int) * 297178043187 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082P00LogDown = q11EdgeS000G017082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082P00LogH0 : Rat := ((8970839691509953156314518495795237884946323784685502771614869674405459661112121770568737354889482261769931766604468 : Rat) / 8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415)
def q11EdgeS000G017082P00LogH1 : Rat := ((33910326631164252487035189890106337658115068946225906052360780745238273012890303461262696797 : Rat) / 101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535)
def q11EdgeS000G017082P00LogH2 : Rat := ((230531346674880437922814064668214521935346541423914832963288825196448 : Rat) / 1148018963010414050114465083183795758723104764396338810717480218802015)
def q11EdgeS000G017082P00LogH3 : Rat := ((2611272767664052495394179554295868481548418887 : Rat) / 18198838042859599104984436489216728558704742909)
def q11EdgeS000G017082P00LogH4 : Rat := ((3285987702239414369300 : Rat) / 29438263117484812372323)
def q11EdgeS000G017082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P00LogP1 : Rat := ((497296076456362155049 : Rat) / 88314789352454437116969)
def q11EdgeS000G017082P00LogP2 : Rat := ((247303387658891994089808992008967516192401 : Rat) / 7799502018368399616421901352521455096587746961)
def q11EdgeS000G017082P00LogP3 : Rat := ((122983004377133722111607424645933105455938313941476923277582649 : Rat) / 688811377806248430068679049910277455233862858637803286430488131281209)
def q11EdgeS000G017082P00LogP4 : Rat := ((61158965547564213045326151689392089910619222220517556255234840086244974128850144801 : Rat) / 60832231734532739427561809354155840876960604802733505502262371428716919056289373002164735521)
def q11EdgeS000G017082P00LogP5 : Rat := ((30414113606933511823322653953390258840038976164779545457437159510155189118344344817156404361760063250249 : Rat) / 5372385731474952890700857424336059156889158559362786950126779081373985000473709761633106736434003378998163626155849)
def q11EdgeS000G017082P00LogP6 : Rat := ((15124819365626092252203253057076110315606952657766507490761462737936938318138129600840596866992014470485519594470181025857201 : Rat) / 474461114195342312289426572867709533116208355564896058918510158609144141924424869803507875700857813300726762486273011679535434739836501681)
theorem q11EdgeS000G017082P00LogH6_exact : hsum (q11EdgeS000G017082P00LogY ^ 2) 6 0 = q11EdgeS000G017082P00LogH6 := by
  have hBridge1 : q11EdgeS000G017082P00LogY = N3.frac (22300136243) (297178043187) := rfl
  have hInt2 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22300136243 : Int) * (22300136243 : Int) * (88314789352454437116969 : Int) = (497296076456362155049 : Int) * 297178043187 * 297178043187 := rfl
  have hBridge6 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) = N3.frac (497296076456362155049) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P00LogY ^ 2) = (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) := pow_two q11EdgeS000G017082P00LogY
  have hBridge8 : (q11EdgeS000G017082P00LogY ^ 2) = N3.frac (497296076456362155049) (88314789352454437116969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082P00LogH5_exact : hsum (q11EdgeS000G017082P00LogY ^ 2) 5 1 = q11EdgeS000G017082P00LogH5 := by
  have hBridge1 : q11EdgeS000G017082P00LogY = N3.frac (22300136243) (297178043187) := rfl
  have hInt2 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22300136243 : Int) * (22300136243 : Int) * (88314789352454437116969 : Int) = (497296076456362155049 : Int) * 297178043187 * 297178043187 := rfl
  have hBridge6 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) = N3.frac (497296076456362155049) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P00LogY ^ 2) = (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) := pow_two q11EdgeS000G017082P00LogY
  have hBridge8 : (q11EdgeS000G017082P00LogY ^ 2) = N3.frac (497296076456362155049) (88314789352454437116969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (497296076456362155049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 88314789352454437116969 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH6)) = q11EdgeS000G017082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P00LogY ^ 2) 5 0 q11EdgeS000G017082P00LogH6 q11EdgeS000G017082P00LogH5 q11EdgeS000G017082P00LogH6_exact hBridge32
theorem q11EdgeS000G017082P00LogH4_exact : hsum (q11EdgeS000G017082P00LogY ^ 2) 4 2 = q11EdgeS000G017082P00LogH4 := by
  have hBridge1 : q11EdgeS000G017082P00LogY = N3.frac (22300136243) (297178043187) := rfl
  have hInt2 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22300136243 : Int) * (22300136243 : Int) * (88314789352454437116969 : Int) = (497296076456362155049 : Int) * 297178043187 * 297178043187 := rfl
  have hBridge6 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) = N3.frac (497296076456362155049) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P00LogY ^ 2) = (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) := pow_two q11EdgeS000G017082P00LogY
  have hBridge8 : (q11EdgeS000G017082P00LogY ^ 2) = N3.frac (497296076456362155049) (88314789352454437116969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P00LogH4 = N3.frac (3285987702239414369300) (29438263117484812372323) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (497296076456362155049 : Int) * (1 : Int) * (88314789352454437116969 : Int) = (45208734223305650459 : Int) * 88314789352454437116969 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH5) = N3.frac (45208734223305650459) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29438263117484812372323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88314789352454437116969 + (45208734223305650459 : Int) * 9) * (29438263117484812372323 : Int) = (3285987702239414369300 : Int) * 9 * 88314789352454437116969 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH5)) = N3.frac (3285987702239414369300) (29438263117484812372323) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29438263117484812372323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29438263117484812372323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3285987702239414369300 : Int) * 29438263117484812372323 = (3285987702239414369300 : Int) * 29438263117484812372323 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH5)) = q11EdgeS000G017082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P00LogY ^ 2) 4 1 q11EdgeS000G017082P00LogH5 q11EdgeS000G017082P00LogH4 q11EdgeS000G017082P00LogH5_exact hBridge32
theorem q11EdgeS000G017082P00LogH3_exact : hsum (q11EdgeS000G017082P00LogY ^ 2) 3 3 = q11EdgeS000G017082P00LogH3 := by
  have hBridge1 : q11EdgeS000G017082P00LogY = N3.frac (22300136243) (297178043187) := rfl
  have hInt2 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22300136243 : Int) * (22300136243 : Int) * (88314789352454437116969 : Int) = (497296076456362155049 : Int) * 297178043187 * 297178043187 := rfl
  have hBridge6 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) = N3.frac (497296076456362155049) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P00LogY ^ 2) = (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) := pow_two q11EdgeS000G017082P00LogY
  have hBridge8 : (q11EdgeS000G017082P00LogY ^ 2) = N3.frac (497296076456362155049) (88314789352454437116969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P00LogH3 = N3.frac (2611272767664052495394179554295868481548418887) (18198838042859599104984436489216728558704742909) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P00LogH4 = N3.frac (3285987702239414369300) (29438263117484812372323) := rfl
  have hInt19 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29438263117484812372323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2599834006122799872140633784173818365529248987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (497296076456362155049 : Int) * (3285987702239414369300 : Int) * (2599834006122799872140633784173818365529248987 : Int) = (1634108791607517607649395731721445145595700 : Int) * 88314789352454437116969 * 29438263117484812372323 := rfl
  have hBridge23 : ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH4) = N3.frac (1634108791607517607649395731721445145595700) (2599834006122799872140633784173818365529248987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2599834006122799872140633784173818365529248987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18198838042859599104984436489216728558704742909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2599834006122799872140633784173818365529248987 + (1634108791607517607649395731721445145595700 : Int) * 7) * (18198838042859599104984436489216728558704742909 : Int) = (2611272767664052495394179554295868481548418887 : Int) * 7 * 2599834006122799872140633784173818365529248987 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH4)) = N3.frac (2611272767664052495394179554295868481548418887) (18198838042859599104984436489216728558704742909) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18198838042859599104984436489216728558704742909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18198838042859599104984436489216728558704742909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2611272767664052495394179554295868481548418887 : Int) * 18198838042859599104984436489216728558704742909 = (2611272767664052495394179554295868481548418887 : Int) * 18198838042859599104984436489216728558704742909 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH4)) = q11EdgeS000G017082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P00LogY ^ 2) 3 2 q11EdgeS000G017082P00LogH4 q11EdgeS000G017082P00LogH3 q11EdgeS000G017082P00LogH4_exact hBridge32
theorem q11EdgeS000G017082P00LogH2_exact : hsum (q11EdgeS000G017082P00LogY ^ 2) 2 4 = q11EdgeS000G017082P00LogH2 := by
  have hBridge1 : q11EdgeS000G017082P00LogY = N3.frac (22300136243) (297178043187) := rfl
  have hInt2 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22300136243 : Int) * (22300136243 : Int) * (88314789352454437116969 : Int) = (497296076456362155049 : Int) * 297178043187 * 297178043187 := rfl
  have hBridge6 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) = N3.frac (497296076456362155049) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P00LogY ^ 2) = (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) := pow_two q11EdgeS000G017082P00LogY
  have hBridge8 : (q11EdgeS000G017082P00LogY ^ 2) = N3.frac (497296076456362155049) (88314789352454437116969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P00LogH2 = N3.frac (230531346674880437922814064668214521935346541423914832963288825196448) (1148018963010414050114465083183795758723104764396338810717480218802015) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P00LogH3 = N3.frac (2611272767664052495394179554295868481548418887) (18198838042859599104984436489216728558704742909) := rfl
  have hInt19 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18198838042859599104984436489216728558704742909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (229603792602082810022893016636759151744620952879267762143496043760403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (497296076456362155049 : Int) * (2611272767664052495394179554295868481548418887 : Int) * (229603792602082810022893016636759151744620952879267762143496043760403 : Int) = (185510814559525579984209606291074038145117708929414163958556287209 : Int) * 88314789352454437116969 * 18198838042859599104984436489216728558704742909 := rfl
  have hBridge23 : ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH3) = N3.frac (185510814559525579984209606291074038145117708929414163958556287209) (229603792602082810022893016636759151744620952879267762143496043760403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229603792602082810022893016636759151744620952879267762143496043760403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1148018963010414050114465083183795758723104764396338810717480218802015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 229603792602082810022893016636759151744620952879267762143496043760403 + (185510814559525579984209606291074038145117708929414163958556287209 : Int) * 5) * (1148018963010414050114465083183795758723104764396338810717480218802015 : Int) = (230531346674880437922814064668214521935346541423914832963288825196448 : Int) * 5 * 229603792602082810022893016636759151744620952879267762143496043760403 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH3)) = N3.frac (230531346674880437922814064668214521935346541423914832963288825196448) (1148018963010414050114465083183795758723104764396338810717480218802015) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1148018963010414050114465083183795758723104764396338810717480218802015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1148018963010414050114465083183795758723104764396338810717480218802015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (230531346674880437922814064668214521935346541423914832963288825196448 : Int) * 1148018963010414050114465083183795758723104764396338810717480218802015 = (230531346674880437922814064668214521935346541423914832963288825196448 : Int) * 1148018963010414050114465083183795758723104764396338810717480218802015 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH3)) = q11EdgeS000G017082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P00LogY ^ 2) 2 3 q11EdgeS000G017082P00LogH3 q11EdgeS000G017082P00LogH2 q11EdgeS000G017082P00LogH3_exact hBridge32
theorem q11EdgeS000G017082P00LogH1_exact : hsum (q11EdgeS000G017082P00LogY ^ 2) 1 5 = q11EdgeS000G017082P00LogH1 := by
  have hBridge1 : q11EdgeS000G017082P00LogY = N3.frac (22300136243) (297178043187) := rfl
  have hInt2 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22300136243 : Int) * (22300136243 : Int) * (88314789352454437116969 : Int) = (497296076456362155049 : Int) * 297178043187 * 297178043187 := rfl
  have hBridge6 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) = N3.frac (497296076456362155049) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P00LogY ^ 2) = (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) := pow_two q11EdgeS000G017082P00LogY
  have hBridge8 : (q11EdgeS000G017082P00LogY ^ 2) = N3.frac (497296076456362155049) (88314789352454437116969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P00LogH1 = N3.frac (33910326631164252487035189890106337658115068946225906052360780745238273012890303461262696797) (101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P00LogH2 = N3.frac (230531346674880437922814064668214521935346541423914832963288825196448) (1148018963010414050114465083183795758723104764396338810717480218802015) := rfl
  have hInt19 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1148018963010414050114465083183795758723104764396338810717480218802015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (497296076456362155049 : Int) * (230531346674880437922814064668214521935346541423914832963288825196448 : Int) * (101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535 : Int) = (114642334201619471723073582241981615359177389151736328881685507062206870507318460060065952 : Int) * 88314789352454437116969 * 1148018963010414050114465083183795758723104764396338810717480218802015 := rfl
  have hBridge23 : ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH2) = N3.frac (114642334201619471723073582241981615359177389151736328881685507062206870507318460060065952) (101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535 + (114642334201619471723073582241981615359177389151736328881685507062206870507318460060065952 : Int) * 3) * (101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535 : Int) = (33910326631164252487035189890106337658115068946225906052360780745238273012890303461262696797 : Int) * 3 * 101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH2)) = N3.frac (33910326631164252487035189890106337658115068946225906052360780745238273012890303461262696797) (101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33910326631164252487035189890106337658115068946225906052360780745238273012890303461262696797 : Int) * 101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535 = (33910326631164252487035189890106337658115068946225906052360780745238273012890303461262696797 : Int) * 101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH2)) = q11EdgeS000G017082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P00LogY ^ 2) 1 4 q11EdgeS000G017082P00LogH2 q11EdgeS000G017082P00LogH1 q11EdgeS000G017082P00LogH2_exact hBridge32
theorem q11EdgeS000G017082P00LogH0_exact : hsum (q11EdgeS000G017082P00LogY ^ 2) 0 6 = q11EdgeS000G017082P00LogH0 := by
  have hBridge1 : q11EdgeS000G017082P00LogY = N3.frac (22300136243) (297178043187) := rfl
  have hInt2 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22300136243 : Int) * (22300136243 : Int) * (88314789352454437116969 : Int) = (497296076456362155049 : Int) * 297178043187 * 297178043187 := rfl
  have hBridge6 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) = N3.frac (497296076456362155049) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P00LogY ^ 2) = (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) := pow_two q11EdgeS000G017082P00LogY
  have hBridge8 : (q11EdgeS000G017082P00LogY ^ 2) = N3.frac (497296076456362155049) (88314789352454437116969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P00LogH0 = N3.frac (8970839691509953156314518495795237884946323784685502771614869674405459661112121770568737354889482261769931766604468) (8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P00LogH1 = N3.frac (33910326631164252487035189890106337658115068946225906052360780745238273012890303461262696797) (101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535) := rfl
  have hInt19 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (497296076456362155049 : Int) * (33910326631164252487035189890106337658115068946225906052360780745238273012890303461262696797 : Int) * (8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415 : Int) = (16863472385031671813089455235139290131059519080857854736904538782151326989272167846892794166143296772992389678053 : Int) * 88314789352454437116969 * 101387052890887899045936348923593068128267674671222509170437285714528198427148955003607892535 := rfl
  have hBridge23 : ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH1) = N3.frac (16863472385031671813089455235139290131059519080857854736904538782151326989272167846892794166143296772992389678053) (8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415 + (16863472385031671813089455235139290131059519080857854736904538782151326989272167846892794166143296772992389678053 : Int) * 1) * (8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415 : Int) = (8970839691509953156314518495795237884946323784685502771614869674405459661112121770568737354889482261769931766604468 : Int) * 1 * 8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH1)) = N3.frac (8970839691509953156314518495795237884946323784685502771614869674405459661112121770568737354889482261769931766604468) (8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8970839691509953156314518495795237884946323784685502771614869674405459661112121770568737354889482261769931766604468 : Int) * 8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415 = (8970839691509953156314518495795237884946323784685502771614869674405459661112121770568737354889482261769931766604468 : Int) * 8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P00LogY ^ 2) * q11EdgeS000G017082P00LogH1)) = q11EdgeS000G017082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P00LogY ^ 2) 0 5 q11EdgeS000G017082P00LogH1 q11EdgeS000G017082P00LogH0 q11EdgeS000G017082P00LogH1_exact hBridge32
theorem q11EdgeS000G017082P00LogP0_exact : (q11EdgeS000G017082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P00LogP0 := by
  have hBridge1 : q11EdgeS000G017082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082P00LogP1_exact : (q11EdgeS000G017082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P00LogP1 := by
  have hBridge1 : q11EdgeS000G017082P00LogP1 = N3.frac (497296076456362155049) (88314789352454437116969) := rfl
  have hBridge2 : q11EdgeS000G017082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P00LogY = N3.frac (22300136243) (297178043187) := rfl
  have hInt4 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22300136243 : Int) * (22300136243 : Int) * (88314789352454437116969 : Int) = (497296076456362155049 : Int) * 297178043187 * 297178043187 := rfl
  have hBridge8 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) = N3.frac (497296076456362155049) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P00LogY ^ 2) = (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) := pow_two q11EdgeS000G017082P00LogY
  have hBridge10 : (q11EdgeS000G017082P00LogY ^ 2) = N3.frac (497296076456362155049) (88314789352454437116969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (497296076456362155049 : Int) * (88314789352454437116969 : Int) = (497296076456362155049 : Int) * 1 * 88314789352454437116969 := rfl
  have hBridge15 : (q11EdgeS000G017082P00LogP0 * (q11EdgeS000G017082P00LogY ^ 2)) = N3.frac (497296076456362155049) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (497296076456362155049 : Int) * 88314789352454437116969 = (497296076456362155049 : Int) * 88314789352454437116969 := rfl
  have hBridge19 : (q11EdgeS000G017082P00LogP0 * (q11EdgeS000G017082P00LogY ^ 2)) = q11EdgeS000G017082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P00LogY ^ 2) 0 q11EdgeS000G017082P00LogP0 q11EdgeS000G017082P00LogP1 q11EdgeS000G017082P00LogP0_exact hBridge19
theorem q11EdgeS000G017082P00LogP2_exact : (q11EdgeS000G017082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P00LogP2 := by
  have hBridge1 : q11EdgeS000G017082P00LogP2 = N3.frac (247303387658891994089808992008967516192401) (7799502018368399616421901352521455096587746961) := rfl
  have hBridge2 : q11EdgeS000G017082P00LogP1 = N3.frac (497296076456362155049) (88314789352454437116969) := rfl
  have hBridge3 : q11EdgeS000G017082P00LogY = N3.frac (22300136243) (297178043187) := rfl
  have hInt4 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22300136243 : Int) * (22300136243 : Int) * (88314789352454437116969 : Int) = (497296076456362155049 : Int) * 297178043187 * 297178043187 := rfl
  have hBridge8 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) = N3.frac (497296076456362155049) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P00LogY ^ 2) = (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) := pow_two q11EdgeS000G017082P00LogY
  have hBridge10 : (q11EdgeS000G017082P00LogY ^ 2) = N3.frac (497296076456362155049) (88314789352454437116969) := hBridge9.trans hBridge8
  have hInt11 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7799502018368399616421901352521455096587746961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (497296076456362155049 : Int) * (497296076456362155049 : Int) * (7799502018368399616421901352521455096587746961 : Int) = (247303387658891994089808992008967516192401 : Int) * 88314789352454437116969 * 88314789352454437116969 := rfl
  have hBridge15 : (q11EdgeS000G017082P00LogP1 * (q11EdgeS000G017082P00LogY ^ 2)) = N3.frac (247303387658891994089808992008967516192401) (7799502018368399616421901352521455096587746961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7799502018368399616421901352521455096587746961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7799502018368399616421901352521455096587746961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247303387658891994089808992008967516192401 : Int) * 7799502018368399616421901352521455096587746961 = (247303387658891994089808992008967516192401 : Int) * 7799502018368399616421901352521455096587746961 := rfl
  have hBridge19 : (q11EdgeS000G017082P00LogP1 * (q11EdgeS000G017082P00LogY ^ 2)) = q11EdgeS000G017082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P00LogY ^ 2) 1 q11EdgeS000G017082P00LogP1 q11EdgeS000G017082P00LogP2 q11EdgeS000G017082P00LogP1_exact hBridge19
theorem q11EdgeS000G017082P00LogP3_exact : (q11EdgeS000G017082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P00LogP3 := by
  have hBridge1 : q11EdgeS000G017082P00LogP3 = N3.frac (122983004377133722111607424645933105455938313941476923277582649) (688811377806248430068679049910277455233862858637803286430488131281209) := rfl
  have hBridge2 : q11EdgeS000G017082P00LogP2 = N3.frac (247303387658891994089808992008967516192401) (7799502018368399616421901352521455096587746961) := rfl
  have hBridge3 : q11EdgeS000G017082P00LogY = N3.frac (22300136243) (297178043187) := rfl
  have hInt4 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22300136243 : Int) * (22300136243 : Int) * (88314789352454437116969 : Int) = (497296076456362155049 : Int) * 297178043187 * 297178043187 := rfl
  have hBridge8 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) = N3.frac (497296076456362155049) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P00LogY ^ 2) = (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) := pow_two q11EdgeS000G017082P00LogY
  have hBridge10 : (q11EdgeS000G017082P00LogY ^ 2) = N3.frac (497296076456362155049) (88314789352454437116969) := hBridge9.trans hBridge8
  have hInt11 : (7799502018368399616421901352521455096587746961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (688811377806248430068679049910277455233862858637803286430488131281209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (247303387658891994089808992008967516192401 : Int) * (497296076456362155049 : Int) * (688811377806248430068679049910277455233862858637803286430488131281209 : Int) = (122983004377133722111607424645933105455938313941476923277582649 : Int) * 7799502018368399616421901352521455096587746961 * 88314789352454437116969 := rfl
  have hBridge15 : (q11EdgeS000G017082P00LogP2 * (q11EdgeS000G017082P00LogY ^ 2)) = N3.frac (122983004377133722111607424645933105455938313941476923277582649) (688811377806248430068679049910277455233862858637803286430488131281209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (688811377806248430068679049910277455233862858637803286430488131281209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (688811377806248430068679049910277455233862858637803286430488131281209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122983004377133722111607424645933105455938313941476923277582649 : Int) * 688811377806248430068679049910277455233862858637803286430488131281209 = (122983004377133722111607424645933105455938313941476923277582649 : Int) * 688811377806248430068679049910277455233862858637803286430488131281209 := rfl
  have hBridge19 : (q11EdgeS000G017082P00LogP2 * (q11EdgeS000G017082P00LogY ^ 2)) = q11EdgeS000G017082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P00LogY ^ 2) 2 q11EdgeS000G017082P00LogP2 q11EdgeS000G017082P00LogP3 q11EdgeS000G017082P00LogP2_exact hBridge19
theorem q11EdgeS000G017082P00LogP4_exact : (q11EdgeS000G017082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P00LogP4 := by
  have hBridge1 : q11EdgeS000G017082P00LogP4 = N3.frac (61158965547564213045326151689392089910619222220517556255234840086244974128850144801) (60832231734532739427561809354155840876960604802733505502262371428716919056289373002164735521) := rfl
  have hBridge2 : q11EdgeS000G017082P00LogP3 = N3.frac (122983004377133722111607424645933105455938313941476923277582649) (688811377806248430068679049910277455233862858637803286430488131281209) := rfl
  have hBridge3 : q11EdgeS000G017082P00LogY = N3.frac (22300136243) (297178043187) := rfl
  have hInt4 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22300136243 : Int) * (22300136243 : Int) * (88314789352454437116969 : Int) = (497296076456362155049 : Int) * 297178043187 * 297178043187 := rfl
  have hBridge8 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) = N3.frac (497296076456362155049) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P00LogY ^ 2) = (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) := pow_two q11EdgeS000G017082P00LogY
  have hBridge10 : (q11EdgeS000G017082P00LogY ^ 2) = N3.frac (497296076456362155049) (88314789352454437116969) := hBridge9.trans hBridge8
  have hInt11 : (688811377806248430068679049910277455233862858637803286430488131281209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60832231734532739427561809354155840876960604802733505502262371428716919056289373002164735521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122983004377133722111607424645933105455938313941476923277582649 : Int) * (497296076456362155049 : Int) * (60832231734532739427561809354155840876960604802733505502262371428716919056289373002164735521 : Int) = (61158965547564213045326151689392089910619222220517556255234840086244974128850144801 : Int) * 688811377806248430068679049910277455233862858637803286430488131281209 * 88314789352454437116969 := rfl
  have hBridge15 : (q11EdgeS000G017082P00LogP3 * (q11EdgeS000G017082P00LogY ^ 2)) = N3.frac (61158965547564213045326151689392089910619222220517556255234840086244974128850144801) (60832231734532739427561809354155840876960604802733505502262371428716919056289373002164735521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60832231734532739427561809354155840876960604802733505502262371428716919056289373002164735521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60832231734532739427561809354155840876960604802733505502262371428716919056289373002164735521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61158965547564213045326151689392089910619222220517556255234840086244974128850144801 : Int) * 60832231734532739427561809354155840876960604802733505502262371428716919056289373002164735521 = (61158965547564213045326151689392089910619222220517556255234840086244974128850144801 : Int) * 60832231734532739427561809354155840876960604802733505502262371428716919056289373002164735521 := rfl
  have hBridge19 : (q11EdgeS000G017082P00LogP3 * (q11EdgeS000G017082P00LogY ^ 2)) = q11EdgeS000G017082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P00LogY ^ 2) 3 q11EdgeS000G017082P00LogP3 q11EdgeS000G017082P00LogP4 q11EdgeS000G017082P00LogP3_exact hBridge19
theorem q11EdgeS000G017082P00LogP5_exact : (q11EdgeS000G017082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P00LogP5 := by
  have hBridge1 : q11EdgeS000G017082P00LogP5 = N3.frac (30414113606933511823322653953390258840038976164779545457437159510155189118344344817156404361760063250249) (5372385731474952890700857424336059156889158559362786950126779081373985000473709761633106736434003378998163626155849) := rfl
  have hBridge2 : q11EdgeS000G017082P00LogP4 = N3.frac (61158965547564213045326151689392089910619222220517556255234840086244974128850144801) (60832231734532739427561809354155840876960604802733505502262371428716919056289373002164735521) := rfl
  have hBridge3 : q11EdgeS000G017082P00LogY = N3.frac (22300136243) (297178043187) := rfl
  have hInt4 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22300136243 : Int) * (22300136243 : Int) * (88314789352454437116969 : Int) = (497296076456362155049 : Int) * 297178043187 * 297178043187 := rfl
  have hBridge8 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) = N3.frac (497296076456362155049) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P00LogY ^ 2) = (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) := pow_two q11EdgeS000G017082P00LogY
  have hBridge10 : (q11EdgeS000G017082P00LogY ^ 2) = N3.frac (497296076456362155049) (88314789352454437116969) := hBridge9.trans hBridge8
  have hInt11 : (60832231734532739427561809354155840876960604802733505502262371428716919056289373002164735521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5372385731474952890700857424336059156889158559362786950126779081373985000473709761633106736434003378998163626155849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61158965547564213045326151689392089910619222220517556255234840086244974128850144801 : Int) * (497296076456362155049 : Int) * (5372385731474952890700857424336059156889158559362786950126779081373985000473709761633106736434003378998163626155849 : Int) = (30414113606933511823322653953390258840038976164779545457437159510155189118344344817156404361760063250249 : Int) * 60832231734532739427561809354155840876960604802733505502262371428716919056289373002164735521 * 88314789352454437116969 := rfl
  have hBridge15 : (q11EdgeS000G017082P00LogP4 * (q11EdgeS000G017082P00LogY ^ 2)) = N3.frac (30414113606933511823322653953390258840038976164779545457437159510155189118344344817156404361760063250249) (5372385731474952890700857424336059156889158559362786950126779081373985000473709761633106736434003378998163626155849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5372385731474952890700857424336059156889158559362786950126779081373985000473709761633106736434003378998163626155849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5372385731474952890700857424336059156889158559362786950126779081373985000473709761633106736434003378998163626155849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30414113606933511823322653953390258840038976164779545457437159510155189118344344817156404361760063250249 : Int) * 5372385731474952890700857424336059156889158559362786950126779081373985000473709761633106736434003378998163626155849 = (30414113606933511823322653953390258840038976164779545457437159510155189118344344817156404361760063250249 : Int) * 5372385731474952890700857424336059156889158559362786950126779081373985000473709761633106736434003378998163626155849 := rfl
  have hBridge19 : (q11EdgeS000G017082P00LogP4 * (q11EdgeS000G017082P00LogY ^ 2)) = q11EdgeS000G017082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P00LogY ^ 2) 4 q11EdgeS000G017082P00LogP4 q11EdgeS000G017082P00LogP5 q11EdgeS000G017082P00LogP4_exact hBridge19
theorem q11EdgeS000G017082P00LogP6_exact : (q11EdgeS000G017082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P00LogP6 := by
  have hBridge1 : q11EdgeS000G017082P00LogP6 = N3.frac (15124819365626092252203253057076110315606952657766507490761462737936938318138129600840596866992014470485519594470181025857201) (474461114195342312289426572867709533116208355564896058918510158609144141924424869803507875700857813300726762486273011679535434739836501681) := rfl
  have hBridge2 : q11EdgeS000G017082P00LogP5 = N3.frac (30414113606933511823322653953390258840038976164779545457437159510155189118344344817156404361760063250249) (5372385731474952890700857424336059156889158559362786950126779081373985000473709761633106736434003378998163626155849) := rfl
  have hBridge3 : q11EdgeS000G017082P00LogY = N3.frac (22300136243) (297178043187) := rfl
  have hInt4 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22300136243 : Int) * (22300136243 : Int) * (88314789352454437116969 : Int) = (497296076456362155049 : Int) * 297178043187 * 297178043187 := rfl
  have hBridge8 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) = N3.frac (497296076456362155049) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P00LogY ^ 2) = (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) := pow_two q11EdgeS000G017082P00LogY
  have hBridge10 : (q11EdgeS000G017082P00LogY ^ 2) = N3.frac (497296076456362155049) (88314789352454437116969) := hBridge9.trans hBridge8
  have hInt11 : (5372385731474952890700857424336059156889158559362786950126779081373985000473709761633106736434003378998163626155849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (474461114195342312289426572867709533116208355564896058918510158609144141924424869803507875700857813300726762486273011679535434739836501681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30414113606933511823322653953390258840038976164779545457437159510155189118344344817156404361760063250249 : Int) * (497296076456362155049 : Int) * (474461114195342312289426572867709533116208355564896058918510158609144141924424869803507875700857813300726762486273011679535434739836501681 : Int) = (15124819365626092252203253057076110315606952657766507490761462737936938318138129600840596866992014470485519594470181025857201 : Int) * 5372385731474952890700857424336059156889158559362786950126779081373985000473709761633106736434003378998163626155849 * 88314789352454437116969 := rfl
  have hBridge15 : (q11EdgeS000G017082P00LogP5 * (q11EdgeS000G017082P00LogY ^ 2)) = N3.frac (15124819365626092252203253057076110315606952657766507490761462737936938318138129600840596866992014470485519594470181025857201) (474461114195342312289426572867709533116208355564896058918510158609144141924424869803507875700857813300726762486273011679535434739836501681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (474461114195342312289426572867709533116208355564896058918510158609144141924424869803507875700857813300726762486273011679535434739836501681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (474461114195342312289426572867709533116208355564896058918510158609144141924424869803507875700857813300726762486273011679535434739836501681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15124819365626092252203253057076110315606952657766507490761462737936938318138129600840596866992014470485519594470181025857201 : Int) * 474461114195342312289426572867709533116208355564896058918510158609144141924424869803507875700857813300726762486273011679535434739836501681 = (15124819365626092252203253057076110315606952657766507490761462737936938318138129600840596866992014470485519594470181025857201 : Int) * 474461114195342312289426572867709533116208355564896058918510158609144141924424869803507875700857813300726762486273011679535434739836501681 := rfl
  have hBridge19 : (q11EdgeS000G017082P00LogP5 * (q11EdgeS000G017082P00LogY ^ 2)) = q11EdgeS000G017082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P00LogY ^ 2) 5 q11EdgeS000G017082P00LogP5 q11EdgeS000G017082P00LogP6 q11EdgeS000G017082P00LogP5_exact hBridge19
def q11EdgeS000G017082P00LogPositive : QI := ⟨((1689571483247 : Rat) / 1099511627776), ((1689571483249 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G017082P00LogPositive_exact : logPos q11EdgeS000G017082P00LogArgument q11EdgeS000G017082P00LogK = q11EdgeS000G017082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082P00LogArgument q11EdgeS000G017082P00LogK q11EdgeS000G017082P00LogDown q11EdgeS000G017082P00LogUp q11EdgeS000G017082P00LogY q11EdgeS000G017082P00LogH0 q11EdgeS000G017082P00LogP6 q11EdgeS000G017082P00LogPositive
    q11EdgeS000G017082P00LogDown_exact q11EdgeS000G017082P00LogUp_exact q11EdgeS000G017082P00LogY_exact q11EdgeS000G017082P00LogH0_exact q11EdgeS000G017082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P00LogDown = N3.frac (159739089715) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G017082P00LogUp = N3.frac (1277912717721) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G017082P00LogY = N3.frac (22300136243) (297178043187) := rfl
  have hBridge7 : q11EdgeS000G017082P00LogH0 = N3.frac (8970839691509953156314518495795237884946323784685502771614869674405459661112121770568737354889482261769931766604468) (8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415) := rfl
  have hBridge8 : q11EdgeS000G017082P00LogP6 = N3.frac (15124819365626092252203253057076110315606952657766507490761462737936938318138129600840596866992014470485519594470181025857201) (474461114195342312289426572867709533116208355564896058918510158609144141924424869803507875700857813300726762486273011679535434739836501681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (159739089715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159739089714 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (297178043187 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297178043186 rfl
  have hInt15 : (0 : Int) * 297178043187 ≤ (22300136243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22300136243 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G017082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2660925131542476892269149830578784954878988618210675005775759948282943836281777225001178115614941470898700331479059028191084605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22300136243 : Int) * (8970839691509953156314518495795237884946323784685502771614869674405459661112121770568737354889482261769931766604468 : Int) * (2660925131542476892269149830578784954878988618210675005775759948282943836281777225001178115614941470898700331479059028191084605 : Int) = (200050947334784045776361638215177227464898179140478108713965706863930800465840924382489230610518896645201268716093313892533724 : Int) * 297178043187 * 8953976219124921484501429040560098594815264265604644916877965135623308334122849602721844560723338964996939376926415 := rfl
  have hBridge21 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogH0) = N3.frac (200050947334784045776361638215177227464898179140478108713965706863930800465840924382489230610518896645201268716093313892533724) (2660925131542476892269149830578784954878988618210675005775759948282943836281777225001178115614941470898700331479059028191084605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2660925131542476892269149830578784954878988618210675005775759948282943836281777225001178115614941470898700331479059028191084605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2660925131542476892269149830578784954878988618210675005775759948282943836281777225001178115614941470898700331479059028191084605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (200050947334784045776361638215177227464898179140478108713965706863930800465840924382489230610518896645201268716093313892533724 : Int) * (2660925131542476892269149830578784954878988618210675005775759948282943836281777225001178115614941470898700331479059028191084605 : Int) = (400101894669568091552723276430354454929796358280956217427931413727861600931681848764978461221037793290402537432186627785067448 : Int) * 1 * 2660925131542476892269149830578784954878988618210675005775759948282943836281777225001178115614941470898700331479059028191084605 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogH0)) = N3.frac (400101894669568091552723276430354454929796358280956217427931413727861600931681848764978461221037793290402537432186627785067448) (2660925131542476892269149830578784954878988618210675005775759948282943836281777225001178115614941470898700331479059028191084605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (474461114195342312289426572867709533116208355564896058918510158609144141924424869803507875700857813300726762486273011679535434739836501681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (140999425484895576435795650915145586070180173379754932778451108428846457661924791248603715689124151134029760840632332559573536829211952005875216097347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22300136243 : Int) * (15124819365626092252203253057076110315606952657766507490761462737936938318138129600840596866992014470485519594470181025857201 : Int) * (140999425484895576435795650915145586070180173379754932778451108428846457661924791248603715689124151134029760840632332559573536829211952005875216097347 : Int) = (337285532504226688219819260100603515258532773506244069126260682869961529236767568191936517459360872284854589315331146277489088162635843 : Int) * 297178043187 * 474461114195342312289426572867709533116208355564896058918510158609144141924424869803507875700857813300726762486273011679535434739836501681 := rfl
  have hBridge31 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogP6) = N3.frac (337285532504226688219819260100603515258532773506244069126260682869961529236767568191936517459360872284854589315331146277489088162635843) (140999425484895576435795650915145586070180173379754932778451108428846457661924791248603715689124151134029760840632332559573536829211952005875216097347) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (297178043187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (22300136243 : Int) * (22300136243 : Int) * (88314789352454437116969 : Int) = (497296076456362155049 : Int) * 297178043187 * 297178043187 := rfl
  have hBridge36 : (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) = N3.frac (497296076456362155049) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G017082P00LogY ^ 2) = (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogY) := pow_two q11EdgeS000G017082P00LogY
  have hBridge38 : (q11EdgeS000G017082P00LogY ^ 2) = N3.frac (497296076456362155049) (88314789352454437116969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 88314789352454437116969 - (497296076456362155049 : Int) * 1) * (88314789352454437116969 : Int) = (87817493275998074961920 : Int) * 1 * 88314789352454437116969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G017082P00LogY ^ 2)) = N3.frac (87817493275998074961920) (88314789352454437116969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (140999425484895576435795650915145586070180173379754932778451108428846457661924791248603715689124151134029760840632332559573536829211952005875216097347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88314789352454437116969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (140205464908299454567815116011160309275381473998350926201751270974767343318191539680222932731995161537917646779111671679810236558829668209171323944960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (87817493275998074961920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (337285532504226688219819260100603515258532773506244069126260682869961529236767568191936517459360872284854589315331146277489088162635843 : Int) * 88314789352454437116969 * (140205464908299454567815116011160309275381473998350926201751270974767343318191539680222932731995161537917646779111671679810236558829668209171323944960 : Int) = (337285532504226688219819260100603515258532773506244069126260682869961529236767568191936517459360872284854589315331146277489088162635843 : Int) * 140999425484895576435795650915145586070180173379754932778451108428846457661924791248603715689124151134029760840632332559573536829211952005875216097347 * (87817493275998074961920 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogP6) / ((1 : Rat) - (q11EdgeS000G017082P00LogY ^ 2))) = N3.frac (337285532504226688219819260100603515258532773506244069126260682869961529236767568191936517459360872284854589315331146277489088162635843) (140205464908299454567815116011160309275381473998350926201751270974767343318191539680222932731995161537917646779111671679810236558829668209171323944960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (140205464908299454567815116011160309275381473998350926201751270974767343318191539680222932731995161537917646779111671679810236558829668209171323944960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (70102732454149727283907558005580154637690736999175463100875635487383671659095769840111466365997580768958823389555835839905118279414834104585661972480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (337285532504226688219819260100603515258532773506244069126260682869961529236767568191936517459360872284854589315331146277489088162635843 : Int) * (70102732454149727283907558005580154637690736999175463100875635487383671659095769840111466365997580768958823389555835839905118279414834104585661972480 : Int) = (337285532504226688219819260100603515258532773506244069126260682869961529236767568191936517459360872284854589315331146277489088162635843 : Int) * 1 * 140205464908299454567815116011160309275381473998350926201751270974767343318191539680222932731995161537917646779111671679810236558829668209171323944960 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogP6) / ((1 : Rat) - (q11EdgeS000G017082P00LogY ^ 2)))) = N3.frac (337285532504226688219819260100603515258532773506244069126260682869961529236767568191936517459360872284854589315331146277489088162635843) (70102732454149727283907558005580154637690736999175463100875635487383671659095769840111466365997580768958823389555835839905118279414834104585661972480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G017082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G017082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G017082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G017082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1277912717721 : Int) * 137438953472 - (159739089715 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS000G017082P00LogUp - q11EdgeS000G017082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277912717720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (159739089715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1277912717720 : Int) = (1 : Int) * 1099511627776 * (159739089715 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G017082P00LogUp - q11EdgeS000G017082P00LogDown) / q11EdgeS000G017082P00LogDown) = N3.frac (1) (1277912717720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2660925131542476892269149830578784954878988618210675005775759948282943836281777225001178115614941470898700331479059028191084605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (70102732454149727283907558005580154637690736999175463100875635487383671659095769840111466365997580768958823389555835839905118279414834104585661972480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14020546490829945456781511601116030927538147399835092620175127097476734331819153968022293273199516153791764677911167167981023655882966820917132394496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((400101894669568091552723276430354454929796358280956217427931413727861600931681848764978461221037793290402537432186627785067448 : Int) * 70102732454149727283907558005580154637690736999175463100875635487383671659095769840111466365997580768958823389555835839905118279414834104585661972480 - (337285532504226688219819260100603515258532773506244069126260682869961529236767568191936517459360872284854589315331146277489088162635843 : Int) * 2660925131542476892269149830578784954878988618210675005775759948282943836281777225001178115614941470898700331479059028191084605) * (14020546490829945456781511601116030927538147399835092620175127097476734331819153968022293273199516153791764677911167167981023655882966820917132394496 : Int) = (2108156726691465697515837734251433018715532236092559615911984237720872670226396710951211546777921359347322474539654086968688321966964098608801367641 : Int) * 2660925131542476892269149830578784954878988618210675005775759948282943836281777225001178115614941470898700331479059028191084605 * 70102732454149727283907558005580154637690736999175463100875635487383671659095769840111466365997580768958823389555835839905118279414834104585661972480 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogP6) / ((1 : Rat) - (q11EdgeS000G017082P00LogY ^ 2))))) = N3.frac (2108156726691465697515837734251433018715532236092559615911984237720872670226396710951211546777921359347322474539654086968688321966964098608801367641) (14020546490829945456781511601116030927538147399835092620175127097476734331819153968022293273199516153791764677911167167981023655882966820917132394496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G017082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14020546490829945456781511601116030927538147399835092620175127097476734331819153968022293273199516153791764677911167167981023655882966820917132394496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6685517545142147758856540489728942359704087924878641424262584255922667661580636009226938854789503170867807711558898529043685748998149309595648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2108156726691465697515837734251433018715532236092559615911984237720872670226396710951211546777921359347322474539654086968688321966964098608801367641 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14020546490829945456781511601116030927538147399835092620175127097476734331819153968022293273199516153791764677911167167981023655882966820917132394496) * (6685517545142147758856540489728942359704087924878641424262584255922667661580636009226938854789503170867807711558898529043685748998149309595648000000000000000000000 : Int) = (10273342736601013798411410209182105173135288573175045179882819676014742519518604587350131463958340844587793366715603148306271406828686540064297109251440475113312557 : Int) * 14020546490829945456781511601116030927538147399835092620175127097476734331819153968022293273199516153791764677911167167981023655882966820917132394496 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogP6) / ((1 : Rat) - (q11EdgeS000G017082P00LogY ^ 2))))) + ((q11EdgeS000G017082P00LogK : Rat) * L2.lo)) = N3.frac (10273342736601013798411410209182105173135288573175045179882819676014742519518604587350131463958340844587793366715603148306271406828686540064297109251440475113312557) (6685517545142147758856540489728942359704087924878641424262584255922667661580636009226938854789503170867807711558898529043685748998149309595648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2660925131542476892269149830578784954878988618210675005775759948282943836281777225001178115614941470898700331479059028191084605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (70102732454149727283907558005580154637690736999175463100875635487383671659095769840111466365997580768958823389555835839905118279414834104585661972480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (70102732454149727283907558005580154637690736999175463100875635487383671659095769840111466365997580768958823389555835839905118279414834104585661972480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((400101894669568091552723276430354454929796358280956217427931413727861600931681848764978461221037793290402537432186627785067448 : Int) * 70102732454149727283907558005580154637690736999175463100875635487383671659095769840111466365997580768958823389555835839905118279414834104585661972480 + (337285532504226688219819260100603515258532773506244069126260682869961529236767568191936517459360872284854589315331146277489088162635843 : Int) * 2660925131542476892269149830578784954878988618210675005775759948282943836281777225001178115614941470898700331479059028191084605) * (70102732454149727283907558005580154637690736999175463100875635487383671659095769840111466365997580768958823389555835839905118279414834104585661972480 : Int) = (10540783633458003058644197124633604732097862387493315145106933676742615872497723477814531269025990669771531094442840144022072272127375471220332109891 : Int) * 2660925131542476892269149830578784954878988618210675005775759948282943836281777225001178115614941470898700331479059028191084605 * 70102732454149727283907558005580154637690736999175463100875635487383671659095769840111466365997580768958823389555835839905118279414834104585661972480 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogP6) / ((1 : Rat) - (q11EdgeS000G017082P00LogY ^ 2))))) = N3.frac (10540783633458003058644197124633604732097862387493315145106933676742615872497723477814531269025990669771531094442840144022072272127375471220332109891) (70102732454149727283907558005580154637690736999175463100875635487383671659095769840111466365997580768958823389555835839905118279414834104585661972480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (70102732454149727283907558005580154637690736999175463100875635487383671659095769840111466365997580768958823389555835839905118279414834104585661972480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277912717720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14020546490829945456781511601116030927538147399835092620175127097476734331819153968022293273199516153791764677911167167981023655882966820917132394496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10540783633458003058644197124633604732097862387493315145106933676742615872497723477814531269025990669771531094442840144022072272127375471220332109891 : Int) * 1277912717720 + (1 : Int) * 70102732454149727283907558005580154637690736999175463100875635487383671659095769840111466365997580768958823389555835839905118279414834104585661972480) * (14020546490829945456781511601116030927538147399835092620175127097476734331819153968022293273199516153791764677911167167981023655882966820917132394496 : Int) = (2108156726702572054689235683762367391621549906745980237104046971368899014583469714889083864770450319779621816213173520310917095547011974644620736935 : Int) * 70102732454149727283907558005580154637690736999175463100875635487383671659095769840111466365997580768958823389555835839905118279414834104585661972480 * 1277912717720 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogP6) / ((1 : Rat) - (q11EdgeS000G017082P00LogY ^ 2))))) + ((q11EdgeS000G017082P00LogUp - q11EdgeS000G017082P00LogDown) / q11EdgeS000G017082P00LogDown)) = N3.frac (2108156726702572054689235683762367391621549906745980237104046971368899014583469714889083864770450319779621816213173520310917095547011974644620736935) (14020546490829945456781511601116030927538147399835092620175127097476734331819153968022293273199516153791764677911167167981023655882966820917132394496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G017082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14020546490829945456781511601116030927538147399835092620175127097476734331819153968022293273199516153791764677911167167981023655882966820917132394496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6685517545142147758856540489728942359704087924878641424262584255922667661580636009226938854789503170867807711558898529043685748998149309595648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2108156726702572054689235683762367391621549906745980237104046971368899014583469714889083864770450319779621816213173520310917095547011974644620736935 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14020546490829945456781511601116030927538147399835092620175127097476734331819153968022293273199516153791764677911167167981023655882966820917132394496) * (6685517545142147758856540489728942359704087924878641424262584255922667661580636009226938854789503170867807711558898529043685748998149309595648000000000000000000000 : Int) = (10273342736606309722217333214521057363448427865823194995941521681614573399491741135455765097884812205923711759001864928878119466929180071468688119824716009572347603 : Int) * 14020546490829945456781511601116030927538147399835092620175127097476734331819153968022293273199516153791764677911167167981023655882966820917132394496 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogP6) / ((1 : Rat) - (q11EdgeS000G017082P00LogY ^ 2))))) + ((q11EdgeS000G017082P00LogUp - q11EdgeS000G017082P00LogDown) / q11EdgeS000G017082P00LogDown)) + ((q11EdgeS000G017082P00LogK : Rat) * L2.hi)) = N3.frac (10273342736606309722217333214521057363448427865823194995941521681614573399491741135455765097884812205923711759001864928878119466929180071468688119824716009572347603) (6685517545142147758856540489728942359704087924878641424262584255922667661580636009226938854789503170867807711558898529043685748998149309595648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6685517545142147758856540489728942359704087924878641424262584255922667661580636009226938854789503170867807711558898529043685748998149309595648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689571483247 : Int) * 6685517545142147758856540489728942359704087924878641424262584255922667661580636009226938854789503170867807711558898529043685748998149309595648000000000000000000000 ≤ (10273342736601013798411410209182105173135288573175045179882819676014742519518604587350131463958340844587793366715603148306271406828686540064297109251440475113312557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1266226556684366111040208854607405312677910653710696427079046703584163150265965668352795915619768995655182133952172516895386366668753118233569664609107594530783232 rfl
  have hInt114 : (10273342736601013798411410209182105173135288573175045179882819676014742519518604587350131463958340844587793366715603148306271406828686540064297109251440475113312557 : Int) * 1099511627776 < ((1689571483247 : Int)+1) * 6685517545142147758856540489728942359704087924878641424262584255922667661580636009226938854789503170867807711558898529043685748998149309595648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5419290988457781647816331635121537047026177271167944997183537552338504511314670340874142939169734175212625577606726012148299382329396191362078335390892405469216767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogP6) / ((1 : Rat) - (q11EdgeS000G017082P00LogY ^ 2))))) + ((q11EdgeS000G017082P00LogK : Rat) * L2.lo))) = N3.frac (1689571483247) 1099511627776 := root129_rdn_cert (1689571483247 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6685517545142147758856540489728942359704087924878641424262584255922667661580636009226938854789503170867807711558898529043685748998149309595648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689571483249 : Int)-1) * 6685517545142147758856540489728942359704087924878641424262584255922667661580636009226938854789503170867807711558898529043685748998149309595648000000000000000000000 < (10273342736606309722217333214521057363448427865823194995941521681614573399491741135455765097884812205923711759001864928878119466929180071468688119824716009572347603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403638815970291062540929754318785773166256618250481949602380557235340648628295693514481859132567263351986941002066669493221473071139158041731481819110612221820927 rfl
  have hInt118 : (10273342736606309722217333214521057363448427865823194995941521681614573399491741135455765097884812205923711759001864928878119466929180071468688119824716009572347603 : Int) * 1099511627776 ≤ (1689571483249 : Int) * 6685517545142147758856540489728942359704087924878641424262584255922667661580636009226938854789503170867807711558898529043685748998149309595648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6281878729171856696315610735410156586537831306628159474660203698687327012952340315712456995656935907515820770556831859550464275927010151553916518180889387778179072 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogP6) / ((1 : Rat) - (q11EdgeS000G017082P00LogY ^ 2))))) + ((q11EdgeS000G017082P00LogUp - q11EdgeS000G017082P00LogDown) / q11EdgeS000G017082P00LogDown)) + ((q11EdgeS000G017082P00LogK : Rat) * L2.hi))) = N3.frac (1689571483249) 1099511627776 := root129_rup_cert (1689571483249 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G017082P00LogPositive.lo = N3.frac (1689571483247) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G017082P00LogPositive.hi = N3.frac (1689571483249) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689571483247 : Int) * 1099511627776 = (1689571483247 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogP6) / ((1 : Rat) - (q11EdgeS000G017082P00LogY ^ 2))))) + ((q11EdgeS000G017082P00LogK : Rat) * L2.lo))) = q11EdgeS000G017082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689571483249 : Int) * 1099511627776 = (1689571483249 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082P00LogY * q11EdgeS000G017082P00LogP6) / ((1 : Rat) - (q11EdgeS000G017082P00LogY ^ 2))))) + ((q11EdgeS000G017082P00LogUp - q11EdgeS000G017082P00LogDown) / q11EdgeS000G017082P00LogDown)) + ((q11EdgeS000G017082P00LogK : Rat) * L2.hi))) = q11EdgeS000G017082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G017082P00LogValue : QI := ⟨((1689571483247 : Rat) / 1099511627776), ((1689571483249 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G017082P00LogValue_exact : logI q11EdgeS000G017082P00LogArgument = q11EdgeS000G017082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082P00LogArgument q11EdgeS000G017082P00LogK q11EdgeS000G017082P00LogPositive q11EdgeS000G017082P00LogValue q11EdgeS000G017082P00LogK_exact q11EdgeS000G017082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P00LogArgument = N3.frac (7266710721608768006675955578993921237265121) (1563063115207179488583807040719528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563063115207179488583807040719528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563063115207179488583807040719528024999999 rfl
  have hInt7 : (0 : Int) * 1563063115207179488583807040719528025000000 < (7266710721608768006675955578993921237265121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7266710721608768006675955578993921237265120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P00LogPositive.lo = N3.frac (1689571483247) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G017082P00LogPositive.hi = N3.frac (1689571483249) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G017082P00LogValue.lo = N3.frac (1689571483247) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G017082P00LogValue.hi = N3.frac (1689571483249) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1689571483247 : Int) * 1099511627776 = (1689571483247 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G017082P00LogPositive.lo = q11EdgeS000G017082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1689571483249 : Int) * 1099511627776 = (1689571483249 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G017082P00LogPositive.hi = q11EdgeS000G017082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082P00AtanMagnitude : Rat := ((2695409864637958036239 : Rat) / 38423732525000000000)
def q11EdgeS000G017082P00AtanReduced : Rat := ((38423732525000000000 : Rat) / 2695409864637958036239)
def q11EdgeS000G017082P00AtanRatio : Rat := ((38423732525000000000 : Rat) / 2695409864637958036239)
def q11EdgeS000G017082P00AtanDown : Rat := ((15673809481 : Rat) / 1099511627776)
def q11EdgeS000G017082P00AtanUp : Rat := ((7836904741 : Rat) / 549755813888)
def q11EdgeS000G017082P00AtanIndex : Nat := 0
theorem q11EdgeS000G017082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082P00AtanArgument = q11EdgeS000G017082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082P00AtanArgument = N3.frac (2695409864637958036239) (38423732525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (0 : Int) * 38423732525000000000 ≤ (2695409864637958036239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695409864637958036239 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082P00AtanMagnitude = N3.frac (2695409864637958036239) (38423732525000000000) := rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695409864637958036239 : Int) * 38423732525000000000 = (2695409864637958036239 : Int) * 38423732525000000000 := rfl
  have hBridge11 : q11EdgeS000G017082P00AtanArgument = q11EdgeS000G017082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082P00AtanMagnitude = q11EdgeS000G017082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G017082P00AtanMagnitude = N3.frac (2695409864637958036239) (38423732525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (1 : Int) * 38423732525000000000 < (2695409864637958036239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2656986132112958036238 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2695409864637958036239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695409864637958036239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 38423732525000000000 * (2695409864637958036239 : Int) = (38423732525000000000 : Int) * 1 * (2695409864637958036239 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082P00AtanMagnitude) = N3.frac (38423732525000000000) (2695409864637958036239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082P00AtanReduced = N3.frac (38423732525000000000) (2695409864637958036239) := rfl
  have hInt14 : (2695409864637958036239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2695409864637958036239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (38423732525000000000 : Int) * 2695409864637958036239 = (38423732525000000000 : Int) * 2695409864637958036239 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082P00AtanMagnitude) = q11EdgeS000G017082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082P00AtanIndex_exact : atIdx q11EdgeS000G017082P00AtanReduced = q11EdgeS000G017082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G017082P00AtanReduced = N3.frac (38423732525000000000) (2695409864637958036239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2695409864637958036239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2695409864637958036238 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (38423732525000000000 : Int) * 8 < (1 : Int) * 2695409864637958036239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388020004437958036238 rfl
  have hBridge13 : q11EdgeS000G017082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082P00AtanIndex]
theorem q11EdgeS000G017082P00AtanRatio_exact : (q11EdgeS000G017082P00AtanReduced - (q11EdgeS000G017082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082P00AtanReduced * ((q11EdgeS000G017082P00AtanIndex : Rat) / 4)) = q11EdgeS000G017082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G017082P00AtanReduced = N3.frac (38423732525000000000) (2695409864637958036239) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2695409864637958036239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2695409864637958036239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((38423732525000000000 : Int) * 1 - (0 : Int) * 2695409864637958036239) * (2695409864637958036239 : Int) = (38423732525000000000 : Int) * 2695409864637958036239 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082P00AtanReduced - ((q11EdgeS000G017082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (38423732525000000000) (2695409864637958036239) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2695409864637958036239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38423732525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2695409864637958036239 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082P00AtanReduced * ((q11EdgeS000G017082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082P00AtanReduced * ((q11EdgeS000G017082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2695409864637958036239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2695409864637958036239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38423732525000000000 : Int) * 1 * (2695409864637958036239 : Int) = (38423732525000000000 : Int) * 2695409864637958036239 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P00AtanReduced - ((q11EdgeS000G017082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P00AtanReduced * ((q11EdgeS000G017082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38423732525000000000) (2695409864637958036239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082P00AtanRatio = N3.frac (38423732525000000000) (2695409864637958036239) := rfl
  have hInt35 : (2695409864637958036239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2695409864637958036239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38423732525000000000 : Int) * 2695409864637958036239 = (38423732525000000000 : Int) * 2695409864637958036239 := rfl
  have hBridge38 : ((q11EdgeS000G017082P00AtanReduced - ((q11EdgeS000G017082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P00AtanReduced * ((q11EdgeS000G017082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082P00AtanDown_exact : rdn q11EdgeS000G017082P00AtanRatio = q11EdgeS000G017082P00AtanDown := by
  have hBridge1 : q11EdgeS000G017082P00AtanRatio = N3.frac (38423732525000000000) (2695409864637958036239) := rfl
  have hInt2 : 0 < (2695409864637958036239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15673809481 : Int) * 2695409864637958036239 ≤ (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2249031313517020218041 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 < ((15673809481 : Int)+1) * 2695409864637958036239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446378551120937818197 rfl
  have hBridge5 : (rdn q11EdgeS000G017082P00AtanRatio) = N3.frac (15673809481) 1099511627776 := root129_rdn_cert (15673809481 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P00AtanDown = N3.frac (15673809481) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15673809481 : Int) * 1099511627776 = (15673809481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082P00AtanRatio) = q11EdgeS000G017082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082P00AtanUp_exact : rup q11EdgeS000G017082P00AtanRatio = q11EdgeS000G017082P00AtanUp := by
  have hBridge1 : q11EdgeS000G017082P00AtanRatio = N3.frac (38423732525000000000) (2695409864637958036239) := rfl
  have hInt2 : 0 < (2695409864637958036239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15673809482 : Int)-1) * 2695409864637958036239 < (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2249031313517020218040 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 ≤ (15673809482 : Int) * 2695409864637958036239 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 446378551120937818198 rfl
  have hBridge5 : (rup q11EdgeS000G017082P00AtanRatio) = N3.frac (15673809482) 1099511627776 := root129_rup_cert (15673809482 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P00AtanUp = N3.frac (7836904741) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15673809482 : Int) * 549755813888 = (7836904741 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082P00AtanRatio) = q11EdgeS000G017082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082P00AtanH0 : Rat := ((813353620161635408737928560509791106365173870502585369576526599761434417826200715981049292677163488073036204814740533407583 : Rat) / (315 * 2 ^ 400))
def q11EdgeS000G017082P00AtanH1 : Rat := ((224251297066097061381788066715421475868630010329672502978142855255922319234314942866473842287779537 : Rat) / (315 * 2 ^ 320))
def q11EdgeS000G017082P00AtanH2 : Rat := ((111295210626029650809216850752788469726720117391357293837782186712419019263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS000G017082P00AtanH3 : Rat := ((13151436118348356907013442859973194886954730283325 : Rat) / (63 * 2 ^ 160))
def q11EdgeS000G017082P00AtanH4 : Rat := ((1208724818275281886578517 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G017082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P00AtanP1 : Rat := ((245668303646685489361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G017082P00AtanP2 : Rat := ((60352915416640062910284970916076044188321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G017082P00AtanP3 : Rat := ((14826798350537856857555870336892219451524121587076425925952881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G017082P00AtanP4 : Rat := ((3642474399288109778427104972837037525770930581785011874368230406462649399712799041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G017082P00AtanP5 : Rat := ((894840506749589676732438669970557764729099507616621470080893197939694244026310391804341763684136502801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G017082P00AtanP6 : Rat := ((219833949327512112836580416686914882777301254300266991828057306818849419234418970470707235799579239876042049249587832200161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G017082P00AtanH6_exact : hsum (-q11EdgeS000G017082P00AtanDown ^ 2) 6 0 = q11EdgeS000G017082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G017082P00AtanDown = N3.frac (15673809481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15673809481 : Int) * (15673809481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245668303646685489361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P00AtanDown ^ 2) = (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) := pow_two q11EdgeS000G017082P00AtanDown
  have hBridge8 : (q11EdgeS000G017082P00AtanDown ^ 2) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P00AtanDown ^ 2)) = N3.frac (-245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082P00AtanH5_exact : hsum (-q11EdgeS000G017082P00AtanDown ^ 2) 5 1 = q11EdgeS000G017082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G017082P00AtanDown = N3.frac (15673809481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15673809481 : Int) * (15673809481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245668303646685489361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P00AtanDown ^ 2) = (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) := pow_two q11EdgeS000G017082P00AtanDown
  have hBridge8 : (q11EdgeS000G017082P00AtanDown ^ 2) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P00AtanDown ^ 2)) = N3.frac (-245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-245668303646685489361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH6)) = q11EdgeS000G017082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P00AtanDown ^ 2) 5 0 q11EdgeS000G017082P00AtanH6 q11EdgeS000G017082P00AtanH5 q11EdgeS000G017082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_82f2c24df1dff241 : q11EdgeS000G017082P00AtanH4 = N3.frac (1208724818275281886578517) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P00AtanH4_exact : hsum (-q11EdgeS000G017082P00AtanDown ^ 2) 4 2 = q11EdgeS000G017082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G017082P00AtanDown = N3.frac (15673809481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15673809481 : Int) * (15673809481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245668303646685489361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P00AtanDown ^ 2) = (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) := pow_two q11EdgeS000G017082P00AtanDown
  have hBridge8 : (q11EdgeS000G017082P00AtanDown ^ 2) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P00AtanDown ^ 2)) = N3.frac (-245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P00AtanH4 = N3.frac (1208724818275281886578517) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_82f2c24df1dff241
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-245668303646685489361 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-22333482149698680851 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH5) = N3.frac (-22333482149698680851) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-22333482149698680851 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208724818275281886578517 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH5)) = N3.frac (1208724818275281886578517) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208724818275281886578517 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208724818275281886578517 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH5)) = q11EdgeS000G017082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P00AtanDown ^ 2) 4 1 q11EdgeS000G017082P00AtanH5 q11EdgeS000G017082P00AtanH4 q11EdgeS000G017082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7e62cd5bd88680ca : q11EdgeS000G017082P00AtanH3 = N3.frac (13151436118348356907013442859973194886954730283325) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P00AtanH3_exact : hsum (-q11EdgeS000G017082P00AtanDown ^ 2) 3 3 = q11EdgeS000G017082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G017082P00AtanDown = N3.frac (15673809481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15673809481 : Int) * (15673809481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245668303646685489361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P00AtanDown ^ 2) = (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) := pow_two q11EdgeS000G017082P00AtanDown
  have hBridge8 : (q11EdgeS000G017082P00AtanDown ^ 2) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P00AtanDown ^ 2)) = N3.frac (-245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P00AtanH3 = N3.frac (13151436118348356907013442859973194886954730283325) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7e62cd5bd88680ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P00AtanH4 = N3.frac (1208724818275281886578517) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_82f2c24df1dff241
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-245668303646685489361 : Int) * (1208724818275281886578517 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-296945375681336688531519210478898564094657637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH4) = N3.frac (-296945375681336688531519210478898564094657637) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-296945375681336688531519210478898564094657637 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13151436118348356907013442859973194886954730283325 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH4)) = N3.frac (13151436118348356907013442859973194886954730283325) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13151436118348356907013442859973194886954730283325 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13151436118348356907013442859973194886954730283325 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH4)) = q11EdgeS000G017082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P00AtanDown ^ 2) 3 2 q11EdgeS000G017082P00AtanH4 q11EdgeS000G017082P00AtanH3 q11EdgeS000G017082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_75a40c95288ffe6a : q11EdgeS000G017082P00AtanH2 = N3.frac (111295210626029650809216850752788469726720117391357293837782186712419019263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P00AtanH2_exact : hsum (-q11EdgeS000G017082P00AtanDown ^ 2) 2 4 = q11EdgeS000G017082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G017082P00AtanDown = N3.frac (15673809481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15673809481 : Int) * (15673809481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245668303646685489361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P00AtanDown ^ 2) = (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) := pow_two q11EdgeS000G017082P00AtanDown
  have hBridge8 : (q11EdgeS000G017082P00AtanDown ^ 2) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P00AtanDown ^ 2)) = N3.frac (-245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P00AtanH2 = N3.frac (111295210626029650809216850752788469726720117391357293837782186712419019263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_75a40c95288ffe6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P00AtanH3 = N3.frac (13151436118348356907013442859973194886954730283325) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7e62cd5bd88680ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-245668303646685489361 : Int) * (13151436118348356907013442859973194886954730283325 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-3230891001712390906178358803079354082273622361340104775800793803205325 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH3) = N3.frac (-3230891001712390906178358803079354082273622361340104775800793803205325) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-3230891001712390906178358803079354082273622361340104775800793803205325 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111295210626029650809216850752788469726720117391357293837782186712419019263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH3)) = N3.frac (111295210626029650809216850752788469726720117391357293837782186712419019263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111295210626029650809216850752788469726720117391357293837782186712419019263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111295210626029650809216850752788469726720117391357293837782186712419019263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH3)) = q11EdgeS000G017082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P00AtanDown ^ 2) 2 3 q11EdgeS000G017082P00AtanH3 q11EdgeS000G017082P00AtanH2 q11EdgeS000G017082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8472c66e7b45d2a4 : q11EdgeS000G017082P00AtanH1 = N3.frac (224251297066097061381788066715421475868630010329672502978142855255922319234314942866473842287779537) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P00AtanH1_exact : hsum (-q11EdgeS000G017082P00AtanDown ^ 2) 1 5 = q11EdgeS000G017082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G017082P00AtanDown = N3.frac (15673809481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15673809481 : Int) * (15673809481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245668303646685489361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P00AtanDown ^ 2) = (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) := pow_two q11EdgeS000G017082P00AtanDown
  have hBridge8 : (q11EdgeS000G017082P00AtanDown ^ 2) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P00AtanDown ^ 2)) = N3.frac (-245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P00AtanH1 = N3.frac (224251297066097061381788066715421475868630010329672502978142855255922319234314942866473842287779537) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8472c66e7b45d2a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P00AtanH2 = N3.frac (111295210626029650809216850752788469726720117391357293837782186712419019263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_75a40c95288ffe6a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-245668303646685489361 : Int) * (111295210626029650809216850752788469726720117391357293837782186712419019263 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-27341705598497269689212432381496164653964517776037866296513565410751972652314885937176840560943 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH2) = N3.frac (-27341705598497269689212432381496164653964517776037866296513565410751972652314885937176840560943) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-27341705598497269689212432381496164653964517776037866296513565410751972652314885937176840560943 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224251297066097061381788066715421475868630010329672502978142855255922319234314942866473842287779537 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH2)) = N3.frac (224251297066097061381788066715421475868630010329672502978142855255922319234314942866473842287779537) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224251297066097061381788066715421475868630010329672502978142855255922319234314942866473842287779537 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224251297066097061381788066715421475868630010329672502978142855255922319234314942866473842287779537 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH2)) = q11EdgeS000G017082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P00AtanDown ^ 2) 1 4 q11EdgeS000G017082P00AtanH2 q11EdgeS000G017082P00AtanH1 q11EdgeS000G017082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e54902e8865d0b0c : q11EdgeS000G017082P00AtanH0 = N3.frac (813353620161635408737928560509791106365173870502585369576526599761434417826200715981049292677163488073036204814740533407583) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P00AtanH0_exact : hsum (-q11EdgeS000G017082P00AtanDown ^ 2) 0 6 = q11EdgeS000G017082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G017082P00AtanDown = N3.frac (15673809481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15673809481 : Int) * (15673809481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245668303646685489361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P00AtanDown ^ 2) = (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) := pow_two q11EdgeS000G017082P00AtanDown
  have hBridge8 : (q11EdgeS000G017082P00AtanDown ^ 2) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P00AtanDown ^ 2)) = N3.frac (-245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P00AtanH0 = N3.frac (813353620161635408737928560509791106365173870502585369576526599761434417826200715981049292677163488073036204814740533407583) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e54902e8865d0b0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P00AtanH1 = N3.frac (224251297066097061381788066715421475868630010329672502978142855255922319234314942866473842287779537) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8472c66e7b45d2a4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-245668303646685489361 : Int) * (224251297066097061381788066715421475868630010329672502978142855255922319234314942866473842287779537 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-55091435740797003685978671157634048683454238620036965131097548869583109104260327288993606079928829273294356674927005857 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH1) = N3.frac (-55091435740797003685978671157634048683454238620036965131097548869583109104260327288993606079928829273294356674927005857) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-55091435740797003685978671157634048683454238620036965131097548869583109104260327288993606079928829273294356674927005857 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813353620161635408737928560509791106365173870502585369576526599761434417826200715981049292677163488073036204814740533407583 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH1)) = N3.frac (813353620161635408737928560509791106365173870502585369576526599761434417826200715981049292677163488073036204814740533407583) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813353620161635408737928560509791106365173870502585369576526599761434417826200715981049292677163488073036204814740533407583 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813353620161635408737928560509791106365173870502585369576526599761434417826200715981049292677163488073036204814740533407583 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P00AtanDown ^ 2)) * q11EdgeS000G017082P00AtanH1)) = q11EdgeS000G017082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P00AtanDown ^ 2) 0 5 q11EdgeS000G017082P00AtanH1 q11EdgeS000G017082P00AtanH0 q11EdgeS000G017082P00AtanH1_exact hBridge33
theorem q11EdgeS000G017082P00AtanP0_exact : (q11EdgeS000G017082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G017082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f6b74e11b69fe9f0 : q11EdgeS000G017082P00AtanP1 = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P00AtanP1_exact : (q11EdgeS000G017082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G017082P00AtanP1 = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6b74e11b69fe9f0
  have hBridge2 : q11EdgeS000G017082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P00AtanDown = N3.frac (15673809481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15673809481 : Int) * (15673809481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245668303646685489361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P00AtanDown ^ 2) = (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) := pow_two q11EdgeS000G017082P00AtanDown
  have hBridge10 : (q11EdgeS000G017082P00AtanDown ^ 2) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (245668303646685489361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245668303646685489361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P00AtanP0 * (q11EdgeS000G017082P00AtanDown ^ 2)) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (245668303646685489361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (245668303646685489361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P00AtanP0 * (q11EdgeS000G017082P00AtanDown ^ 2)) = q11EdgeS000G017082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P00AtanDown ^ 2) 0 q11EdgeS000G017082P00AtanP0 q11EdgeS000G017082P00AtanP1 q11EdgeS000G017082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9279ff3ab0b3549a : q11EdgeS000G017082P00AtanP2 = N3.frac (60352915416640062910284970916076044188321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P00AtanP2_exact : (q11EdgeS000G017082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G017082P00AtanP2 = N3.frac (60352915416640062910284970916076044188321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9279ff3ab0b3549a
  have hBridge2 : q11EdgeS000G017082P00AtanP1 = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6b74e11b69fe9f0
  have hBridge3 : q11EdgeS000G017082P00AtanDown = N3.frac (15673809481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15673809481 : Int) * (15673809481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245668303646685489361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P00AtanDown ^ 2) = (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) := pow_two q11EdgeS000G017082P00AtanDown
  have hBridge10 : (q11EdgeS000G017082P00AtanDown ^ 2) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (245668303646685489361 : Int) * (245668303646685489361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (60352915416640062910284970916076044188321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P00AtanP1 * (q11EdgeS000G017082P00AtanDown ^ 2)) = N3.frac (60352915416640062910284970916076044188321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60352915416640062910284970916076044188321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (60352915416640062910284970916076044188321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P00AtanP1 * (q11EdgeS000G017082P00AtanDown ^ 2)) = q11EdgeS000G017082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P00AtanDown ^ 2) 1 q11EdgeS000G017082P00AtanP1 q11EdgeS000G017082P00AtanP2 q11EdgeS000G017082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_00617defe61b1830 : q11EdgeS000G017082P00AtanP3 = N3.frac (14826798350537856857555870336892219451524121587076425925952881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P00AtanP3_exact : (q11EdgeS000G017082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G017082P00AtanP3 = N3.frac (14826798350537856857555870336892219451524121587076425925952881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00617defe61b1830
  have hBridge2 : q11EdgeS000G017082P00AtanP2 = N3.frac (60352915416640062910284970916076044188321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9279ff3ab0b3549a
  have hBridge3 : q11EdgeS000G017082P00AtanDown = N3.frac (15673809481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15673809481 : Int) * (15673809481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245668303646685489361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P00AtanDown ^ 2) = (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) := pow_two q11EdgeS000G017082P00AtanDown
  have hBridge10 : (q11EdgeS000G017082P00AtanDown ^ 2) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60352915416640062910284970916076044188321 : Int) * (245668303646685489361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14826798350537856857555870336892219451524121587076425925952881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P00AtanP2 * (q11EdgeS000G017082P00AtanDown ^ 2)) = N3.frac (14826798350537856857555870336892219451524121587076425925952881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14826798350537856857555870336892219451524121587076425925952881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14826798350537856857555870336892219451524121587076425925952881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P00AtanP2 * (q11EdgeS000G017082P00AtanDown ^ 2)) = q11EdgeS000G017082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P00AtanDown ^ 2) 2 q11EdgeS000G017082P00AtanP2 q11EdgeS000G017082P00AtanP3 q11EdgeS000G017082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1357a59bbcf0b482 : q11EdgeS000G017082P00AtanP4 = N3.frac (3642474399288109778427104972837037525770930581785011874368230406462649399712799041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P00AtanP4_exact : (q11EdgeS000G017082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G017082P00AtanP4 = N3.frac (3642474399288109778427104972837037525770930581785011874368230406462649399712799041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1357a59bbcf0b482
  have hBridge2 : q11EdgeS000G017082P00AtanP3 = N3.frac (14826798350537856857555870336892219451524121587076425925952881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00617defe61b1830
  have hBridge3 : q11EdgeS000G017082P00AtanDown = N3.frac (15673809481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15673809481 : Int) * (15673809481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245668303646685489361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P00AtanDown ^ 2) = (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) := pow_two q11EdgeS000G017082P00AtanDown
  have hBridge10 : (q11EdgeS000G017082P00AtanDown ^ 2) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14826798350537856857555870336892219451524121587076425925952881 : Int) * (245668303646685489361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3642474399288109778427104972837037525770930581785011874368230406462649399712799041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P00AtanP3 * (q11EdgeS000G017082P00AtanDown ^ 2)) = N3.frac (3642474399288109778427104972837037525770930581785011874368230406462649399712799041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3642474399288109778427104972837037525770930581785011874368230406462649399712799041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3642474399288109778427104972837037525770930581785011874368230406462649399712799041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P00AtanP3 * (q11EdgeS000G017082P00AtanDown ^ 2)) = q11EdgeS000G017082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P00AtanDown ^ 2) 3 q11EdgeS000G017082P00AtanP3 q11EdgeS000G017082P00AtanP4 q11EdgeS000G017082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d2ee251e5041d4e5 : q11EdgeS000G017082P00AtanP5 = N3.frac (894840506749589676732438669970557764729099507616621470080893197939694244026310391804341763684136502801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P00AtanP5_exact : (q11EdgeS000G017082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G017082P00AtanP5 = N3.frac (894840506749589676732438669970557764729099507616621470080893197939694244026310391804341763684136502801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d2ee251e5041d4e5
  have hBridge2 : q11EdgeS000G017082P00AtanP4 = N3.frac (3642474399288109778427104972837037525770930581785011874368230406462649399712799041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1357a59bbcf0b482
  have hBridge3 : q11EdgeS000G017082P00AtanDown = N3.frac (15673809481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15673809481 : Int) * (15673809481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245668303646685489361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P00AtanDown ^ 2) = (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) := pow_two q11EdgeS000G017082P00AtanDown
  have hBridge10 : (q11EdgeS000G017082P00AtanDown ^ 2) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3642474399288109778427104972837037525770930581785011874368230406462649399712799041 : Int) * (245668303646685489361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (894840506749589676732438669970557764729099507616621470080893197939694244026310391804341763684136502801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P00AtanP4 * (q11EdgeS000G017082P00AtanDown ^ 2)) = N3.frac (894840506749589676732438669970557764729099507616621470080893197939694244026310391804341763684136502801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (894840506749589676732438669970557764729099507616621470080893197939694244026310391804341763684136502801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (894840506749589676732438669970557764729099507616621470080893197939694244026310391804341763684136502801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P00AtanP4 * (q11EdgeS000G017082P00AtanDown ^ 2)) = q11EdgeS000G017082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P00AtanDown ^ 2) 4 q11EdgeS000G017082P00AtanP4 q11EdgeS000G017082P00AtanP5 q11EdgeS000G017082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c0b98ea20b03cc73 : q11EdgeS000G017082P00AtanP6 = N3.frac (219833949327512112836580416686914882777301254300266991828057306818849419234418970470707235799579239876042049249587832200161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P00AtanP6_exact : (q11EdgeS000G017082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G017082P00AtanP6 = N3.frac (219833949327512112836580416686914882777301254300266991828057306818849419234418970470707235799579239876042049249587832200161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c0b98ea20b03cc73
  have hBridge2 : q11EdgeS000G017082P00AtanP5 = N3.frac (894840506749589676732438669970557764729099507616621470080893197939694244026310391804341763684136502801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d2ee251e5041d4e5
  have hBridge3 : q11EdgeS000G017082P00AtanDown = N3.frac (15673809481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15673809481 : Int) * (15673809481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245668303646685489361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P00AtanDown ^ 2) = (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanDown) := pow_two q11EdgeS000G017082P00AtanDown
  have hBridge10 : (q11EdgeS000G017082P00AtanDown ^ 2) = N3.frac (245668303646685489361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (894840506749589676732438669970557764729099507616621470080893197939694244026310391804341763684136502801 : Int) * (245668303646685489361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (219833949327512112836580416686914882777301254300266991828057306818849419234418970470707235799579239876042049249587832200161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P00AtanP5 * (q11EdgeS000G017082P00AtanDown ^ 2)) = N3.frac (219833949327512112836580416686914882777301254300266991828057306818849419234418970470707235799579239876042049249587832200161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219833949327512112836580416686914882777301254300266991828057306818849419234418970470707235799579239876042049249587832200161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (219833949327512112836580416686914882777301254300266991828057306818849419234418970470707235799579239876042049249587832200161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P00AtanP5 * (q11EdgeS000G017082P00AtanDown ^ 2)) = q11EdgeS000G017082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P00AtanDown ^ 2) 5 q11EdgeS000G017082P00AtanP5 q11EdgeS000G017082P00AtanP6 q11EdgeS000G017082P00AtanP5_exact hBridge19
def q11EdgeS000G017082P00AtanSeries : QI := ⟨((200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909 : Rat) / (4095 * 2 ^ 520)), ((200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G017082P00AtanShifted : QI := ⟨((200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909 : Rat) / (4095 * 2 ^ 520)), ((200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G017082P00AtanPositive : QI := ⟨((417294432245950629405142567354999929224445654146403198441907856067900419822745220193430684272308118572723920616903350035430771486785650839551473559373257238446910913520374937 : Rat) / (78105926513671875 * 2 ^ 520)), ((417294432246194456469348204809670290995263888919357712846646870485831641232541439921614154398983752636958403661759181949580568400576220201153160437318898166135151472423693159 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS000G017082P00AtanValue : QI := ⟨((1711436078269 : Rat) / 1099511627776), ((1711436078271 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b0a72e553b7d55bf : q11EdgeS000G017082P00AtanSeries.lo = N3.frac (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ccc1337e84bc1271 : q11EdgeS000G017082P00AtanSeries.hi = N3.frac (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P00AtanSeries_exact : atser q11EdgeS000G017082P00AtanRatio = q11EdgeS000G017082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082P00AtanRatio q11EdgeS000G017082P00AtanDown q11EdgeS000G017082P00AtanUp q11EdgeS000G017082P00AtanH0 q11EdgeS000G017082P00AtanP6 q11EdgeS000G017082P00AtanSeries
    q11EdgeS000G017082P00AtanDown_exact q11EdgeS000G017082P00AtanUp_exact q11EdgeS000G017082P00AtanH0_exact q11EdgeS000G017082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P00AtanDown = N3.frac (15673809481) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082P00AtanUp = N3.frac (7836904741) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G017082P00AtanH0 = N3.frac (813353620161635408737928560509791106365173870502585369576526599761434417826200715981049292677163488073036204814740533407583) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e54902e8865d0b0c
  have hBridge7 : q11EdgeS000G017082P00AtanP6 = N3.frac (219833949327512112836580416686914882777301254300266991828057306818849419234418970470707235799579239876042049249587832200161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c0b98ea20b03cc73
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (15673809481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15673809481 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (15673809481 : Int) * (813353620161635408737928560509791106365173870502585369576526599761434417826200715981049292677163488073036204814740533407583 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (12748349683095113821941854916019046036275941659696888800680451574389463116284020192352758619891668951546185287481538021078771662694423 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanH0) = N3.frac (12748349683095113821941854916019046036275941659696888800680451574389463116284020192352758619891668951546185287481538021078771662694423) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15673809481 : Int) * (219833949327512112836580416686914882777301254300266991828057306818849419234418970470707235799579239876042049249587832200161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3445635439215232928320335938686297098314868011244716797345954137428607976707779820890030105250747705779881136282858699681120571526441 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanP6) = N3.frac (3445635439215232928320335938686297098314868011244716797345954137428607976707779820890030105250747705779881136282858699681120571526441) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3445635439215232928320335938686297098314868011244716797345954137428607976707779820890030105250747705779881136282858699681120571526441 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3445635439215232928320335938686297098314868011244716797345954137428607976707779820890030105250747705779881136282858699681120571526441 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanP6) / (13 : Rat)) = N3.frac (3445635439215232928320335938686297098314868011244716797345954137428607976707779820890030105250747705779881136282858699681120571526441) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((12748349683095113821941854916019046036275941659696888800680451574389463116284020192352758619891668951546185287481538021078771662694423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3445635439215232928320335938686297098314868011244716797345954137428607976707779820890030105250747705779881136282858699681120571526441 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanH0) - ((q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanP6) / (13 : Rat))) = N3.frac (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((12748349683095113821941854916019046036275941659696888800680451574389463116284020192352758619891668951546185287481538021078771662694423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3445635439215232928320335938686297098314868011244716797345954137428607976707779820890030105250747705779881136282858699681120571526441 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (200353518161805561496786060045752117633414255777455318647178557990918044235205611421032209496307713548230419772711610674283653052768374960734512800409515962739 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanH0) + ((q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanP6) / (13 : Rat))) = N3.frac (200353518161805561496786060045752117633414255777455318647178557990918044235205611421032209496307713548230419772711610674283653052768374960734512800409515962739) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7836904741 : Int) * 1099511627776 - (15673809481 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G017082P00AtanUp - q11EdgeS000G017082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((200353518161805561496786060045752117633414255777455318647178557990918044235205611421032209496307713548230419772711610674283653052768374960734512800409515962739 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanH0) + ((q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P00AtanUp - q11EdgeS000G017082P00AtanDown)) = N3.frac (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082P00AtanSeries.lo = N3.frac (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0a72e553b7d55bf
  have hBridge52 : q11EdgeS000G017082P00AtanSeries.hi = N3.frac (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccc1337e84bc1271
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanH0) - ((q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanP6) / (13 : Rat))) = q11EdgeS000G017082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanH0) + ((q11EdgeS000G017082P00AtanDown * q11EdgeS000G017082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P00AtanUp - q11EdgeS000G017082P00AtanDown)) = q11EdgeS000G017082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d6c3e82014c60bbe : q11EdgeS000G017082P00AtanShifted.lo = N3.frac (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_418f4757f6d9906f : q11EdgeS000G017082P00AtanShifted.hi = N3.frac (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P00AtanShifted_exact : atanS q11EdgeS000G017082P00AtanReduced = q11EdgeS000G017082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082P00AtanReduced q11EdgeS000G017082P00AtanRatio q11EdgeS000G017082P00AtanIndex q11EdgeS000G017082P00AtanSeries q11EdgeS000G017082P00AtanShifted
    q11EdgeS000G017082P00AtanIndex_exact q11EdgeS000G017082P00AtanRatio_exact q11EdgeS000G017082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P00AtanSeries.lo = N3.frac (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0a72e553b7d55bf
  have hBridge5 : q11EdgeS000G017082P00AtanSeries.hi = N3.frac (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccc1337e84bc1271
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082P00AtanSeries.lo) = N3.frac (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082P00AtanSeries.hi) = N3.frac (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082P00AtanShifted.lo = N3.frac (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6c3e82014c60bbe
  have hBridge17 : q11EdgeS000G017082P00AtanShifted.hi = N3.frac (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_418f4757f6d9906f
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082P00AtanSeries.lo) = q11EdgeS000G017082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082P00AtanSeries.hi) = q11EdgeS000G017082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ed63427f605376f2 : q11EdgeS000G017082P00AtanPositive.lo = N3.frac (417294432245950629405142567354999929224445654146403198441907856067900419822745220193430684272308118572723920616903350035430771486785650839551473559373257238446910913520374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_319bfc944b112215 : q11EdgeS000G017082P00AtanPositive.hi = N3.frac (417294432246194456469348204809670290995263888919357712846646870485831641232541439921614154398983752636958403661759181949580568400576220201153160437318898166135151472423693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P00AtanPositive_exact : atanP q11EdgeS000G017082P00AtanMagnitude = q11EdgeS000G017082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082P00AtanMagnitude q11EdgeS000G017082P00AtanReduced q11EdgeS000G017082P00AtanShifted q11EdgeS000G017082P00AtanPositive
    q11EdgeS000G017082P00AtanReduced_exact q11EdgeS000G017082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P00AtanMagnitude = N3.frac (2695409864637958036239) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (1 : Int) * 38423732525000000000 < (2695409864637958036239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2656986132112958036238 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082P00AtanShifted.lo = N3.frac (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6c3e82014c60bbe
  have hBridge24 : q11EdgeS000G017082P00AtanShifted.hi = N3.frac (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_418f4757f6d9906f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (200353518174589121810330048233259758289417271799495828041391614853686291984871508691499149710700367040275419394611101957225813173525234421141198328738774233459 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (417294432245950629405142567354999929224445654146403198441907856067900419822745220193430684272308118572723920616903350035430771486785650839551473559373257238446910913520374937 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P00AtanShifted.hi) = N3.frac (417294432245950629405142567354999929224445654146403198441907856067900419822745220193430684272308118572723920616903350035430771486785650839551473559373257238446910913520374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (200353518161805561496783889295425412036669413965813946280006619624070960063623283469925629473282387646943259053745302703229011727652516759753713694449454304909 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (417294432246194456469348204809670290995263888919357712846646870485831641232541439921614154398983752636958403661759181949580568400576220201153160437318898166135151472423693159 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P00AtanShifted.lo) = N3.frac (417294432246194456469348204809670290995263888919357712846646870485831641232541439921614154398983752636958403661759181949580568400576220201153160437318898166135151472423693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082P00AtanPositive.lo = N3.frac (417294432245950629405142567354999929224445654146403198441907856067900419822745220193430684272308118572723920616903350035430771486785650839551473559373257238446910913520374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed63427f605376f2
  have hBridge46 : q11EdgeS000G017082P00AtanPositive.hi = N3.frac (417294432246194456469348204809670290995263888919357712846646870485831641232541439921614154398983752636958403661759181949580568400576220201153160437318898166135151472423693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_319bfc944b112215
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (417294432245950629405142567354999929224445654146403198441907856067900419822745220193430684272308118572723920616903350035430771486785650839551473559373257238446910913520374937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (417294432245950629405142567354999929224445654146403198441907856067900419822745220193430684272308118572723920616903350035430771486785650839551473559373257238446910913520374937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P00AtanShifted.hi) = q11EdgeS000G017082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (417294432246194456469348204809670290995263888919357712846646870485831641232541439921614154398983752636958403661759181949580568400576220201153160437318898166135151472423693159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (417294432246194456469348204809670290995263888919357712846646870485831641232541439921614154398983752636958403661759181949580568400576220201153160437318898166135151472423693159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P00AtanShifted.lo) = q11EdgeS000G017082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082P00AtanValue_exact : atanI q11EdgeS000G017082P00AtanArgument = q11EdgeS000G017082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082P00AtanArgument q11EdgeS000G017082P00AtanMagnitude q11EdgeS000G017082P00AtanPositive q11EdgeS000G017082P00AtanValue
    q11EdgeS000G017082P00AtanMagnitude_exact q11EdgeS000G017082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P00AtanArgument = N3.frac (2695409864637958036239) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (0 : Int) * 38423732525000000000 ≤ (2695409864637958036239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695409864637958036239 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P00AtanPositive.lo = N3.frac (417294432245950629405142567354999929224445654146403198441907856067900419822745220193430684272308118572723920616903350035430771486785650839551473559373257238446910913520374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed63427f605376f2
  have hBridge10 : q11EdgeS000G017082P00AtanPositive.hi = N3.frac (417294432246194456469348204809670290995263888919357712846646870485831641232541439921614154398983752636958403661759181949580568400576220201153160437318898166135151472423693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_319bfc944b112215
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1711436078269 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (417294432245950629405142567354999929224445654146403198441907856067900419822745220193430684272308118572723920616903350035430771486785650839551473559373257238446910913520374937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 200177573043386576988873549165552938315091538256061404441211855936376705721873412199352793833138436960585206936912540512879542095718065666766785623472795083646613522703450112 rfl
  have hInt13 : (417294432245950629405142567354999929224445654146403198441907856067900419822745220193430684272308118572723920616903350035430771486785650839551473559373257238446910913520374937 : Int) * 1099511627776 < ((1711436078269 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 67913117743307442165206687004627432251451445314865601817469707110696652203669433845587026728353113510072412493134629302775351215389948024300820786097099316353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS000G017082P00AtanPositive.lo) = N3.frac (1711436078269) 1099511627776 := root129_rdn_cert (1711436078269 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1711436078271 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (417294432246194456469348204809670290995263888919357712846646870485831641232541439921614154398983752636958403661759181949580568400576220201153160437318898166135151472423693159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 200177574517276260015116197130531738382692468647367829296020707586206453582702068711808302795017882489236158680358462478914709917113941693170270460006986256898041201645584383 rfl
  have hInt17 : (417294432246194456469348204809670290995263888919357712846646870485831641232541439921614154398983752636958403661759181949580568400576220201153160437318898166135151472423693159 : Int) * 1099511627776 ≤ (1711436078271 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 67913116269417759138964039039648632183850514923559176962660855460866904342840777333131517766473667981421460749688707336740183393994071997897335949562908143101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS000G017082P00AtanPositive.hi) = N3.frac (1711436078271) 1099511627776 := root129_rup_cert (1711436078271 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082P00AtanValue.lo = N3.frac (1711436078269) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G017082P00AtanValue.hi = N3.frac (1711436078271) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711436078269 : Int) * 1099511627776 = (1711436078269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082P00AtanPositive.lo) = q11EdgeS000G017082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711436078271 : Int) * 1099511627776 = (1711436078271 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082P00AtanPositive.hi) = q11EdgeS000G017082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082P00 : EV := ⟨⟨((-124143812531 : Rat) / 274877906944), ((-496575250121 : Rat) / 1099511627776)⟩, ⟨((1689571483247 : Rat) / 2199023255552), ((1689571483249 : Rat) / 2199023255552)⟩, ⟨((1711436078269 : Rat) / 1099511627776), ((1711436078271 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G017082P00AtU_exact : edge q11EdgeS000G017082P00U q11EdgeS000G017082Y = q11EdgeS000G017082P00 := by
  refine q11Edge082_exact q11EdgeS000G017082P00U q11EdgeS000G017082Y q11EdgeS000G017082P00LogArgument q11EdgeS000G017082P00AtanArgument q11EdgeS000G017082P00LogValue q11EdgeS000G017082P00AtanValue q11EdgeS000G017082P00
    q11EdgeS000G017082P00LogArgument_exact q11EdgeS000G017082P00AtanArgument_exact q11EdgeS000G017082P00LogValue_exact q11EdgeS000G017082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P00U = N3.frac (2695409864637958036239) (1250225225792208805000) := rfl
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
  have hInt18 : (0 : Int) * 1250225225792208805000 ≤ (2695409864637958036239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695409864637958036239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082P00LogValue.lo = N3.frac (1689571483247) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G017082P00LogValue.hi = N3.frac (1689571483249) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1689571483247 : Int) * (2199023255552 : Int) = (1689571483247 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P00LogValue.lo) = N3.frac (1689571483247) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1689571483249 : Int) * (2199023255552 : Int) = (1689571483249 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P00LogValue.hi) = N3.frac (1689571483249) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082P00AtanValue.lo = N3.frac (1711436078269) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G017082P00AtanValue.hi = N3.frac (1711436078271) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1689571483247 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509451772305 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P00LogValue.lo) - (1 : Rat)) = N3.frac (-509451772305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (549854869238963456929611907072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2695409864637958036239 : Int) * (-509451772305 : Int) * (549854869238963456929611907072000 : Int) = (-274636266525637573747635193312179 : Int) * 1250225225792208805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P00LogValue.lo) - (1 : Rat))) = N3.frac (-274636266525637573747635193312179) (549854869238963456929611907072000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (1711436078269 : Int) * (4295741165929402007262593024 : Int) = (205499256578259440622578125 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082P00AtanValue.lo) = N3.frac (205499256578259440622578125) (4295741165929402007262593024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (549854869238963456929611907072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (549854869238963456929611907072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-274636266525637573747635193312179 : Int) * 4295741165929402007262593024 + (205499256578259440622578125 : Int) * 549854869238963456929611907072000) * (549854869238963456929611907072000 : Int) = (-248332361683620365347945193312179 : Int) * 549854869238963456929611907072000 * 4295741165929402007262593024 := rfl
  have hBridge57 : ((q11EdgeS000G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P00AtanValue.lo)) = N3.frac (-248332361683620365347945193312179) (549854869238963456929611907072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1689571483249 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509451772303 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P00LogValue.hi) - (1 : Rat)) = N3.frac (-509451772303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2695409864637958036239 : Int) * (-509451772303 : Int) * (2749274346194817284648059535360000 : Int) = (-1373181332622797049008900050488417 : Int) * 1250225225792208805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1373181332622797049008900050488417) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (1711436078271 : Int) * (4295741165929402007262593024 : Int) = (205499256578499588950859375 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082P00AtanValue.hi) = N3.frac (205499256578499588950859375) (4295741165929402007262593024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1373181332622797049008900050488417 : Int) * 4295741165929402007262593024 + (205499256578499588950859375 : Int) * 2749274346194817284648059535360000) * (2749274346194817284648059535360000 : Int) = (-1241661808412557312080350050488417 : Int) * 2749274346194817284648059535360000 * 4295741165929402007262593024 := rfl
  have hBridge77 : ((q11EdgeS000G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P00AtanValue.hi)) = N3.frac (-1241661808412557312080350050488417) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (549854869238963456929611907072000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-496575250124 : Int) * 549854869238963456929611907072000 ≤ (-248332361683620365347945193312179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21792330774689701018123261444096 rfl
  have hInt80 : (-248332361683620365347945193312179 : Int) * 1099511627776 < ((-496575250124 : Int)+1) * 549854869238963456929611907072000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528062538464273755911488645627903 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P00AtanValue.lo))) = N3.frac (-496575250124) 1099511627776 := root129_rdn_cert (-496575250124 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749274346194817284648059535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-496575250121 : Int)-1) * 2749274346194817284648059535360000 < (-1241661808412557312080350050488417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 706671299842121596935943810449407 rfl
  have hInt84 : (-1241661808412557312080350050488417 : Int) * 1099511627776 ≤ (-496575250121 : Int) * 2749274346194817284648059535360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2042603046352695687712115724910592 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P00AtanValue.hi))) = N3.frac (-496575250121) 1099511627776 := root129_rup_cert (-496575250121 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082P00.g.lo = N3.frac (-124143812531) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-496575250124 : Int) * 274877906944 = (-124143812531 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P00AtanValue.lo))) = q11EdgeS000G017082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082P00.g.hi = N3.frac (-496575250121) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-496575250121 : Int) * 1099511627776 = (-496575250121 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P00AtanValue.hi))) = q11EdgeS000G017082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082P00.l.lo = N3.frac (1689571483247) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1689571483247 : Int) * 2199023255552 = (1689571483247 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P00LogValue.lo) = q11EdgeS000G017082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082P00.l.hi = N3.frac (1689571483249) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1689571483249 : Int) * 2199023255552 = (1689571483249 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P00LogValue.hi) = q11EdgeS000G017082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082P00.a.lo = N3.frac (1711436078269) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1711436078269 : Int) * 1099511627776 = (1711436078269 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G017082P00AtanValue.lo = q11EdgeS000G017082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082P00.a.hi = N3.frac (1711436078271) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1711436078271 : Int) * 1099511627776 = (1711436078271 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G017082P00AtanValue.hi = q11EdgeS000G017082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082P00_exact : edge (q11EdgeS000G017082X - pinnedEdge 0) q11EdgeS000G017082Y = q11EdgeS000G017082P00 := by
  rw [q11EdgeS000G017082P00U_exact]
  exact q11EdgeS000G017082P00AtU_exact

end Li2Lean.P0.Q11Data
end
