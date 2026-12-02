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
def q11EdgeS000G017082F00U : Rat := ((3633078783982114639989 : Rat) / 1250225225792208805000)
def q11EdgeS000G017082F00LogArgument : Rat := ((13200737833842113554875612672854723077920121 : Rat) / 1563063115207179488583807040719528025000000)
def q11EdgeS000G017082F00AtanArgument : Rat := ((3633078783982114639989 : Rat) / 38423732525000000000)
theorem q11EdgeS000G017082F00U_exact : q11EdgeS000G017082X + frequencyEdge 0 = q11EdgeS000G017082F00U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007966171086010237489 : Int) * 2 + (1 : Int) * 1250225225792208805000) * (1250225225792208805000 : Int) = (3633078783982114639989 : Int) * 1250225225792208805000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G017082X + frequencyEdge 0) = N3.frac (3633078783982114639989) (1250225225792208805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G017082F00U = N3.frac (3633078783982114639989) (1250225225792208805000) := rfl
  have hInt9 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3633078783982114639989 : Int) * 1250225225792208805000 = (3633078783982114639989 : Int) * 1250225225792208805000 := rfl
  have hBridge12 : (q11EdgeS000G017082X + frequencyEdge 0) = q11EdgeS000G017082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G017082F00LogArgument_exact : q11EdgeS000G017082F00U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082F00LogArgument := by
  have hBridge1 : q11EdgeS000G017082F00U = N3.frac (3633078783982114639989) (1250225225792208805000) := rfl
  have hInt2 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3633078783982114639989 : Int) * (3633078783982114639989 : Int) * (1563063115207179488583807040719528025000000 : Int) = (13199261450620960811999987672854723077920121 : Int) * 1250225225792208805000 * 1250225225792208805000 := rfl
  have hBridge6 : (q11EdgeS000G017082F00U * q11EdgeS000G017082F00U) = N3.frac (13199261450620960811999987672854723077920121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F00U ^ 2) = (q11EdgeS000G017082F00U * q11EdgeS000G017082F00U) := pow_two q11EdgeS000G017082F00U
  have hBridge8 : (q11EdgeS000G017082F00U ^ 2) = N3.frac (13199261450620960811999987672854723077920121) (1563063115207179488583807040719528025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13199261450620960811999987672854723077920121 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 1563063115207179488583807040719528025000000) * (1563063115207179488583807040719528025000000 : Int) = (13200737833842113554875612672854723077920121 : Int) * 1563063115207179488583807040719528025000000 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082F00U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (13200737833842113554875612672854723077920121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082F00LogArgument = N3.frac (13200737833842113554875612672854723077920121) (1563063115207179488583807040719528025000000) := rfl
  have hInt23 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13200737833842113554875612672854723077920121 : Int) * 1563063115207179488583807040719528025000000 = (13200737833842113554875612672854723077920121 : Int) * 1563063115207179488583807040719528025000000 := rfl
  have hBridge26 : ((q11EdgeS000G017082F00U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082F00AtanArgument_exact : q11EdgeS000G017082F00U / q11EdgeS000G017082Y = q11EdgeS000G017082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G017082F00U = N3.frac (3633078783982114639989) (1250225225792208805000) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3633078783982114639989 : Int) * 250045045158441761 * (38423732525000000000 : Int) = (3633078783982114639989 : Int) * 1250225225792208805000 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082F00U / q11EdgeS000G017082Y) = N3.frac (3633078783982114639989) (38423732525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082F00AtanArgument = N3.frac (3633078783982114639989) (38423732525000000000) := rfl
  have hInt10 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3633078783982114639989 : Int) * 38423732525000000000 = (3633078783982114639989 : Int) * 38423732525000000000 := rfl
  have hBridge13 : (q11EdgeS000G017082F00U / q11EdgeS000G017082Y) = q11EdgeS000G017082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082F00LogK : Int := 3
def q11EdgeS000G017082F00LogDown : Rat := ((1160730859355 : Rat) / 1099511627776)
def q11EdgeS000G017082F00LogUp : Rat := ((290182714839 : Rat) / 274877906944)
def q11EdgeS000G017082F00LogY : Rat := ((61219231579 : Rat) / 2260242487131)
theorem q11EdgeS000G017082F00LogK_exact : logRed q11EdgeS000G017082F00LogArgument = q11EdgeS000G017082F00LogK := by
  have hBridge1 : q11EdgeS000G017082F00LogArgument = N3.frac (13200737833842113554875612672854723077920121) (1563063115207179488583807040719528025000000) := rfl
  have hInt2 : (1563063115207179488583807040719528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (353084231002021007193976382965153495326281 : Int) * 13200737833842113554875612672854723077920121 + (-2981947639461525415842592938923033086601590 : Int) * 1563063115207179488583807040719528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082F00LogArgument.num = (13200737833842113554875612672854723077920121 : Int) ∧ q11EdgeS000G017082F00LogArgument.den = (1563063115207179488583807040719528025000000 : Nat) := N3.canonical hInt2 (353084231002021007193976382965153495326281) (-2981947639461525415842592938923033086601590) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13200737833842113554875612672854723077920121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13200737833842113554875612672854723077920121 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13200737833842113554875612672854723077920121 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563063115207179488583807040719528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563063115207179488583807040719528025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563063115207179488583807040719528025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12504504921657435908670456325756224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13200737833842113554875612672854723077920121 : Int) * 1 * (12504504921657435908670456325756224200000000 : Int) = (13200737833842113554875612672854723077920121 : Int) * 1563063115207179488583807040719528025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G017082F00LogArgument / pow2z (3 : Int)) = N3.frac (13200737833842113554875612672854723077920121) (12504504921657435908670456325756224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12504504921657435908670456325756224200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12504504921657435908670456325756224199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13200737833842113554875612672854723077920121 : Int) * 3 ≤ (4 : Int) * 12504504921657435908670456325756224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10415806185103402970054987284460727566239637 rfl
  have hBridge42 : (q11EdgeS000G017082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12504504921657435908670456325756224200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12504504921657435908670456325756224199999999 rfl
  have hInt45 : (2 : Int) * 12504504921657435908670456325756224200000000 ≤ (13200737833842113554875612672854723077920121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14593203658211468847285925367051720833760363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G017082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G017082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13200737833842113554875612672854723077920121 : Int) - (Nat.log2 1563063115207179488583807040719528025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G017082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G017082F00LogDown_exact : rdn (q11EdgeS000G017082F00LogArgument / pow2z q11EdgeS000G017082F00LogK) = q11EdgeS000G017082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G017082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G017082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F00LogArgument = N3.frac (13200737833842113554875612672854723077920121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12504504921657435908670456325756224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13200737833842113554875612672854723077920121 : Int) * 1 * (12504504921657435908670456325756224200000000 : Int) = (13200737833842113554875612672854723077920121 : Int) * 1563063115207179488583807040719528025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F00LogArgument / pow2z q11EdgeS000G017082F00LogK) = N3.frac (13200737833842113554875612672854723077920121) (12504504921657435908670456325756224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12504504921657435908670456325756224200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160730859355 : Int) * 12504504921657435908670456325756224200000000 ≤ (13200737833842113554875612672854723077920121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7707961704624724640772804267617734212880896 rfl
  have hInt18 : (13200737833842113554875612672854723077920121 : Int) * 1099511627776 < ((1160730859355 : Int)+1) * 12504504921657435908670456325756224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4796543217032711267897652058138489987119103 rfl
  have hBridge19 : (rdn (q11EdgeS000G017082F00LogArgument / pow2z q11EdgeS000G017082F00LogK)) = N3.frac (1160730859355) 1099511627776 := root129_rdn_cert (1160730859355 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082F00LogDown = N3.frac (1160730859355) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160730859355 : Int) * 1099511627776 = (1160730859355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G017082F00LogArgument / pow2z q11EdgeS000G017082F00LogK)) = q11EdgeS000G017082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082F00LogUp_exact : rup (q11EdgeS000G017082F00LogArgument / pow2z q11EdgeS000G017082F00LogK) = q11EdgeS000G017082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G017082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G017082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F00LogArgument = N3.frac (13200737833842113554875612672854723077920121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12504504921657435908670456325756224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13200737833842113554875612672854723077920121 : Int) * 1 * (12504504921657435908670456325756224200000000 : Int) = (13200737833842113554875612672854723077920121 : Int) * 1563063115207179488583807040719528025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F00LogArgument / pow2z q11EdgeS000G017082F00LogK) = N3.frac (13200737833842113554875612672854723077920121) (12504504921657435908670456325756224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12504504921657435908670456325756224200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160730859356 : Int)-1) * 12504504921657435908670456325756224200000000 < (13200737833842113554875612672854723077920121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7707961704624724640772804267617734212880895 rfl
  have hInt18 : (13200737833842113554875612672854723077920121 : Int) * 1099511627776 ≤ (1160730859356 : Int) * 12504504921657435908670456325756224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4796543217032711267897652058138489987119104 rfl
  have hBridge19 : (rup (q11EdgeS000G017082F00LogArgument / pow2z q11EdgeS000G017082F00LogK)) = N3.frac (1160730859356) 1099511627776 := root129_rup_cert (1160730859356 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082F00LogUp = N3.frac (290182714839) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160730859356 : Int) * 274877906944 = (290182714839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G017082F00LogArgument / pow2z q11EdgeS000G017082F00LogK)) = q11EdgeS000G017082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082F00LogY_exact : logCoordinate q11EdgeS000G017082F00LogDown = q11EdgeS000G017082F00LogY := by
  have hBridge1 : q11EdgeS000G017082F00LogDown = N3.frac (1160730859355) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160730859355 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (61219231579 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082F00LogDown - (1 : Rat)) = N3.frac (61219231579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160730859355 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2260242487131 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082F00LogDown + (1 : Rat)) = N3.frac (2260242487131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61219231579 : Int) * 1099511627776 * (2260242487131 : Int) = (61219231579 : Int) * 1099511627776 * (2260242487131 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082F00LogDown - (1 : Rat)) / (q11EdgeS000G017082F00LogDown + (1 : Rat))) = N3.frac (61219231579) (2260242487131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082F00LogDown = ((q11EdgeS000G017082F00LogDown - (1 : Rat)) / (q11EdgeS000G017082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082F00LogDown = N3.frac (61219231579) (2260242487131) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082F00LogY = N3.frac (61219231579) (2260242487131) := rfl
  have hInt23 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61219231579 : Int) * 2260242487131 = (61219231579 : Int) * 2260242487131 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082F00LogDown = q11EdgeS000G017082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082F00LogH0 : Rat := ((40607230249534864054961667863290886108143275811639660232302139806246742895220162260421934804654459882892399460577783222300204 : Rat) / 40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345)
def q11EdgeS000G017082F00LogH1 : Rat := ((2650068071967311969796833306905039499284900749488448436434848618849315332996600989174542936501105099 : Rat) / 7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145)
def q11EdgeS000G017082F00LogH2 : Rat := ((311268114767713895015081043983000520327265749422344028834479232924776694624 : Rat) / 1555525001439335414946916465840871701634324653828686967199844714224370939945)
def q11EdgeS000G017082F00LogH3 : Rat := ((8704558795481745936259490832678014068138213379047 : Rat) / 60897143646765805995980462766454627906834808125149)
def q11EdgeS000G017082F00LogH4 : Rat := ((189324536214779544728020 : Rat) / 1702898700210709566870387)
def q11EdgeS000G017082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082F00LogP1 : Rat := ((3747794315123230833241 : Rat) / 5108696100632128700611161)
def q11EdgeS000G017082F00LogP2 : Rat := ((14045962228470006857521851488091271150564081 : Rat) / 26098775848613916855420198328480554817214917767921)
def q11EdgeS000G017082F00LogP3 : Rat := ((52641377390295518477717382152972157946450114947542391468795416521 : Rat) / 133330714409085892709735697072074717282942113185316025759986689790660366281)
def q11EdgeS000G017082F00LogP4 : Rat := ((197289054923606121119526713818828738799407796779910805091281839841330347143444487374561 : Rat) / 681146100796193075902218453958805573900108145852782544539990401474734255498488838897882144816662241)
def q11EdgeS000G017082F00LogP5 : Rat := ((739398798478725874658529049446885531930493280735353190282719540621136183249596389208895439750710256496582201 : Rat) / 3479768429098290461331323823215152430920209627818488224887219073841697802801840408700566475506257215839797090250712811871801)
def q11EdgeS000G017082F00LogP6 : Rat := ((2771114613547516211522565370525588552135597086957797904339858843924272909777890932079607906646294042359807728067625973097879743441 : Rat) / 17777079404837224491984178097936248979033331662398189992971270056291134104325385303017139627227095125604828743206474573443335461992682025605081770961)
theorem q11EdgeS000G017082F00LogH6_exact : hsum (q11EdgeS000G017082F00LogY ^ 2) 6 0 = q11EdgeS000G017082F00LogH6 := by
  have hBridge1 : q11EdgeS000G017082F00LogY = N3.frac (61219231579) (2260242487131) := rfl
  have hInt2 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61219231579 : Int) * (61219231579 : Int) * (5108696100632128700611161 : Int) = (3747794315123230833241 : Int) * 2260242487131 * 2260242487131 := rfl
  have hBridge6 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) = N3.frac (3747794315123230833241) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F00LogY ^ 2) = (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) := pow_two q11EdgeS000G017082F00LogY
  have hBridge8 : (q11EdgeS000G017082F00LogY ^ 2) = N3.frac (3747794315123230833241) (5108696100632128700611161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082F00LogH5_exact : hsum (q11EdgeS000G017082F00LogY ^ 2) 5 1 = q11EdgeS000G017082F00LogH5 := by
  have hBridge1 : q11EdgeS000G017082F00LogY = N3.frac (61219231579) (2260242487131) := rfl
  have hInt2 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61219231579 : Int) * (61219231579 : Int) * (5108696100632128700611161 : Int) = (3747794315123230833241 : Int) * 2260242487131 * 2260242487131 := rfl
  have hBridge6 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) = N3.frac (3747794315123230833241) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F00LogY ^ 2) = (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) := pow_two q11EdgeS000G017082F00LogY
  have hBridge8 : (q11EdgeS000G017082F00LogY ^ 2) = N3.frac (3747794315123230833241) (5108696100632128700611161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3747794315123230833241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5108696100632128700611161 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH6)) = q11EdgeS000G017082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F00LogY ^ 2) 5 0 q11EdgeS000G017082F00LogH6 q11EdgeS000G017082F00LogH5 q11EdgeS000G017082F00LogH6_exact hBridge32
theorem q11EdgeS000G017082F00LogH4_exact : hsum (q11EdgeS000G017082F00LogY ^ 2) 4 2 = q11EdgeS000G017082F00LogH4 := by
  have hBridge1 : q11EdgeS000G017082F00LogY = N3.frac (61219231579) (2260242487131) := rfl
  have hInt2 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61219231579 : Int) * (61219231579 : Int) * (5108696100632128700611161 : Int) = (3747794315123230833241 : Int) * 2260242487131 * 2260242487131 := rfl
  have hBridge6 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) = N3.frac (3747794315123230833241) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F00LogY ^ 2) = (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) := pow_two q11EdgeS000G017082F00LogY
  have hBridge8 : (q11EdgeS000G017082F00LogY ^ 2) = N3.frac (3747794315123230833241) (5108696100632128700611161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F00LogH4 = N3.frac (189324536214779544728020) (1702898700210709566870387) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3747794315123230833241 : Int) * (1 : Int) * (5108696100632128700611161 : Int) = (340708574102111893931 : Int) * 5108696100632128700611161 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH5) = N3.frac (340708574102111893931) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1702898700210709566870387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5108696100632128700611161 + (340708574102111893931 : Int) * 9) * (1702898700210709566870387 : Int) = (189324536214779544728020 : Int) * 9 * 5108696100632128700611161 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH5)) = N3.frac (189324536214779544728020) (1702898700210709566870387) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1702898700210709566870387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1702898700210709566870387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (189324536214779544728020 : Int) * 1702898700210709566870387 = (189324536214779544728020 : Int) * 1702898700210709566870387 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH5)) = q11EdgeS000G017082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F00LogY ^ 2) 4 1 q11EdgeS000G017082F00LogH5 q11EdgeS000G017082F00LogH4 q11EdgeS000G017082F00LogH5_exact hBridge32
theorem q11EdgeS000G017082F00LogH3_exact : hsum (q11EdgeS000G017082F00LogY ^ 2) 3 3 = q11EdgeS000G017082F00LogH3 := by
  have hBridge1 : q11EdgeS000G017082F00LogY = N3.frac (61219231579) (2260242487131) := rfl
  have hInt2 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61219231579 : Int) * (61219231579 : Int) * (5108696100632128700611161 : Int) = (3747794315123230833241 : Int) * 2260242487131 * 2260242487131 := rfl
  have hBridge6 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) = N3.frac (3747794315123230833241) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F00LogY ^ 2) = (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) := pow_two q11EdgeS000G017082F00LogY
  have hBridge8 : (q11EdgeS000G017082F00LogY ^ 2) = N3.frac (3747794315123230833241) (5108696100632128700611161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F00LogH3 = N3.frac (8704558795481745936259490832678014068138213379047) (60897143646765805995980462766454627906834808125149) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F00LogH4 = N3.frac (189324536214779544728020) (1702898700210709566870387) := rfl
  have hInt19 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1702898700210709566870387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8699591949537972285140066109493518272404972589307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3747794315123230833241 : Int) * (189324536214779544728020 : Int) * (8699591949537972285140066109493518272404972589307 : Int) = (709549420539093017060674740642256533320112820 : Int) * 5108696100632128700611161 * 1702898700210709566870387 := rfl
  have hBridge23 : ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH4) = N3.frac (709549420539093017060674740642256533320112820) (8699591949537972285140066109493518272404972589307) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8699591949537972285140066109493518272404972589307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60897143646765805995980462766454627906834808125149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8699591949537972285140066109493518272404972589307 + (709549420539093017060674740642256533320112820 : Int) * 7) * (60897143646765805995980462766454627906834808125149 : Int) = (8704558795481745936259490832678014068138213379047 : Int) * 7 * 8699591949537972285140066109493518272404972589307 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH4)) = N3.frac (8704558795481745936259490832678014068138213379047) (60897143646765805995980462766454627906834808125149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60897143646765805995980462766454627906834808125149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60897143646765805995980462766454627906834808125149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8704558795481745936259490832678014068138213379047 : Int) * 60897143646765805995980462766454627906834808125149 = (8704558795481745936259490832678014068138213379047 : Int) * 60897143646765805995980462766454627906834808125149 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH4)) = q11EdgeS000G017082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F00LogY ^ 2) 3 2 q11EdgeS000G017082F00LogH4 q11EdgeS000G017082F00LogH3 q11EdgeS000G017082F00LogH4_exact hBridge32
theorem q11EdgeS000G017082F00LogH2_exact : hsum (q11EdgeS000G017082F00LogY ^ 2) 2 4 = q11EdgeS000G017082F00LogH2 := by
  have hBridge1 : q11EdgeS000G017082F00LogY = N3.frac (61219231579) (2260242487131) := rfl
  have hInt2 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61219231579 : Int) * (61219231579 : Int) * (5108696100632128700611161 : Int) = (3747794315123230833241 : Int) * 2260242487131 * 2260242487131 := rfl
  have hBridge6 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) = N3.frac (3747794315123230833241) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F00LogY ^ 2) = (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) := pow_two q11EdgeS000G017082F00LogY
  have hBridge8 : (q11EdgeS000G017082F00LogY ^ 2) = N3.frac (3747794315123230833241) (5108696100632128700611161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F00LogH2 = N3.frac (311268114767713895015081043983000520327265749422344028834479232924776694624) (1555525001439335414946916465840871701634324653828686967199844714224370939945) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F00LogH3 = N3.frac (8704558795481745936259490832678014068138213379047) (60897143646765805995980462766454627906834808125149) := rfl
  have hInt19 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60897143646765805995980462766454627906834808125149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (311105000287867082989383293168174340326864930765737393439968942844874187989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3747794315123230833241 : Int) * (8704558795481745936259490832678014068138213379047 : Int) * (311105000287867082989383293168174340326864930765737393439968942844874187989 : Int) = (32622895969362405139550162965236000080163731321327078902058015980501327 : Int) * 5108696100632128700611161 * 60897143646765805995980462766454627906834808125149 := rfl
  have hBridge23 : ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH3) = N3.frac (32622895969362405139550162965236000080163731321327078902058015980501327) (311105000287867082989383293168174340326864930765737393439968942844874187989) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (311105000287867082989383293168174340326864930765737393439968942844874187989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1555525001439335414946916465840871701634324653828686967199844714224370939945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 311105000287867082989383293168174340326864930765737393439968942844874187989 + (32622895969362405139550162965236000080163731321327078902058015980501327 : Int) * 5) * (1555525001439335414946916465840871701634324653828686967199844714224370939945 : Int) = (311268114767713895015081043983000520327265749422344028834479232924776694624 : Int) * 5 * 311105000287867082989383293168174340326864930765737393439968942844874187989 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH3)) = N3.frac (311268114767713895015081043983000520327265749422344028834479232924776694624) (1555525001439335414946916465840871701634324653828686967199844714224370939945) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1555525001439335414946916465840871701634324653828686967199844714224370939945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1555525001439335414946916465840871701634324653828686967199844714224370939945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (311268114767713895015081043983000520327265749422344028834479232924776694624 : Int) * 1555525001439335414946916465840871701634324653828686967199844714224370939945 = (311268114767713895015081043983000520327265749422344028834479232924776694624 : Int) * 1555525001439335414946916465840871701634324653828686967199844714224370939945 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH3)) = q11EdgeS000G017082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F00LogY ^ 2) 2 3 q11EdgeS000G017082F00LogH3 q11EdgeS000G017082F00LogH2 q11EdgeS000G017082F00LogH3_exact hBridge32
theorem q11EdgeS000G017082F00LogH1_exact : hsum (q11EdgeS000G017082F00LogY ^ 2) 1 5 = q11EdgeS000G017082F00LogH1 := by
  have hBridge1 : q11EdgeS000G017082F00LogY = N3.frac (61219231579) (2260242487131) := rfl
  have hInt2 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61219231579 : Int) * (61219231579 : Int) * (5108696100632128700611161 : Int) = (3747794315123230833241 : Int) * 2260242487131 * 2260242487131 := rfl
  have hBridge6 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) = N3.frac (3747794315123230833241) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F00LogY ^ 2) = (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) := pow_two q11EdgeS000G017082F00LogY
  have hBridge8 : (q11EdgeS000G017082F00LogY ^ 2) = N3.frac (3747794315123230833241) (5108696100632128700611161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F00LogH1 = N3.frac (2650068071967311969796833306905039499284900749488448436434848618849315332996600989174542936501105099) (7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F00LogH2 = N3.frac (311268114767713895015081043983000520327265749422344028834479232924776694624) (1555525001439335414946916465840871701634324653828686967199844714224370939945) := rfl
  have hInt19 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1555525001439335414946916465840871701634324653828686967199844714224370939945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3747794315123230833241 : Int) * (311268114767713895015081043983000520327265749422344028834479232924776694624 : Int) * (7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145 : Int) = (1166568871005563510428208176351156340035737838738541001552613114237672724699949016112373325196384 : Int) * 5108696100632128700611161 * 1555525001439335414946916465840871701634324653828686967199844714224370939945 := rfl
  have hBridge23 : ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH2) = N3.frac (1166568871005563510428208176351156340035737838738541001552613114237672724699949016112373325196384) (7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145 + (1166568871005563510428208176351156340035737838738541001552613114237672724699949016112373325196384 : Int) * 3) * (7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145 : Int) = (2650068071967311969796833306905039499284900749488448436434848618849315332996600989174542936501105099 : Int) * 3 * 7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH2)) = N3.frac (2650068071967311969796833306905039499284900749488448436434848618849315332996600989174542936501105099) (7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2650068071967311969796833306905039499284900749488448436434848618849315332996600989174542936501105099 : Int) * 7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145 = (2650068071967311969796833306905039499284900749488448436434848618849315332996600989174542936501105099 : Int) * 7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH2)) = q11EdgeS000G017082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F00LogY ^ 2) 1 4 q11EdgeS000G017082F00LogH2 q11EdgeS000G017082F00LogH1 q11EdgeS000G017082F00LogH2_exact hBridge32
theorem q11EdgeS000G017082F00LogH0_exact : hsum (q11EdgeS000G017082F00LogY ^ 2) 0 6 = q11EdgeS000G017082F00LogH0 := by
  have hBridge1 : q11EdgeS000G017082F00LogY = N3.frac (61219231579) (2260242487131) := rfl
  have hInt2 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61219231579 : Int) * (61219231579 : Int) * (5108696100632128700611161 : Int) = (3747794315123230833241 : Int) * 2260242487131 * 2260242487131 := rfl
  have hBridge6 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) = N3.frac (3747794315123230833241) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F00LogY ^ 2) = (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) := pow_two q11EdgeS000G017082F00LogY
  have hBridge8 : (q11EdgeS000G017082F00LogY ^ 2) = N3.frac (3747794315123230833241) (5108696100632128700611161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F00LogH0 = N3.frac (40607230249534864054961667863290886108143275811639660232302139806246742895220162260421934804654459882892399460577783222300204) (40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F00LogH1 = N3.frac (2650068071967311969796833306905039499284900749488448436434848618849315332996600989174542936501105099) (7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145) := rfl
  have hInt19 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3747794315123230833241 : Int) * (2650068071967311969796833306905039499284900749488448436434848618849315332996600989174542936501105099 : Int) * (40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345 : Int) = (9931910054808672762889925780774414074163487090630941951250611426935195865357492248659257081459031428100074319467083795859 : Int) * 5108696100632128700611161 * 7946704509288919218859215296186065028834595034949129686299888017205232980815703120475291689527726145 := rfl
  have hBridge23 : ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH1) = N3.frac (9931910054808672762889925780774414074163487090630941951250611426935195865357492248659257081459031428100074319467083795859) (40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345 + (9931910054808672762889925780774414074163487090630941951250611426935195865357492248659257081459031428100074319467083795859 : Int) * 1) * (40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345 : Int) = (40607230249534864054961667863290886108143275811639660232302139806246742895220162260421934804654459882892399460577783222300204 : Int) * 1 * 40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH1)) = N3.frac (40607230249534864054961667863290886108143275811639660232302139806246742895220162260421934804654459882892399460577783222300204) (40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40607230249534864054961667863290886108143275811639660232302139806246742895220162260421934804654459882892399460577783222300204 : Int) * 40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345 = (40607230249534864054961667863290886108143275811639660232302139806246742895220162260421934804654459882892399460577783222300204 : Int) * 40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082F00LogY ^ 2) * q11EdgeS000G017082F00LogH1)) = q11EdgeS000G017082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F00LogY ^ 2) 0 5 q11EdgeS000G017082F00LogH1 q11EdgeS000G017082F00LogH0 q11EdgeS000G017082F00LogH1_exact hBridge32
theorem q11EdgeS000G017082F00LogP0_exact : (q11EdgeS000G017082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082F00LogP0 := by
  have hBridge1 : q11EdgeS000G017082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082F00LogP1_exact : (q11EdgeS000G017082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082F00LogP1 := by
  have hBridge1 : q11EdgeS000G017082F00LogP1 = N3.frac (3747794315123230833241) (5108696100632128700611161) := rfl
  have hBridge2 : q11EdgeS000G017082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082F00LogY = N3.frac (61219231579) (2260242487131) := rfl
  have hInt4 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61219231579 : Int) * (61219231579 : Int) * (5108696100632128700611161 : Int) = (3747794315123230833241 : Int) * 2260242487131 * 2260242487131 := rfl
  have hBridge8 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) = N3.frac (3747794315123230833241) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F00LogY ^ 2) = (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) := pow_two q11EdgeS000G017082F00LogY
  have hBridge10 : (q11EdgeS000G017082F00LogY ^ 2) = N3.frac (3747794315123230833241) (5108696100632128700611161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3747794315123230833241 : Int) * (5108696100632128700611161 : Int) = (3747794315123230833241 : Int) * 1 * 5108696100632128700611161 := rfl
  have hBridge15 : (q11EdgeS000G017082F00LogP0 * (q11EdgeS000G017082F00LogY ^ 2)) = N3.frac (3747794315123230833241) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3747794315123230833241 : Int) * 5108696100632128700611161 = (3747794315123230833241 : Int) * 5108696100632128700611161 := rfl
  have hBridge19 : (q11EdgeS000G017082F00LogP0 * (q11EdgeS000G017082F00LogY ^ 2)) = q11EdgeS000G017082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F00LogY ^ 2) 0 q11EdgeS000G017082F00LogP0 q11EdgeS000G017082F00LogP1 q11EdgeS000G017082F00LogP0_exact hBridge19
theorem q11EdgeS000G017082F00LogP2_exact : (q11EdgeS000G017082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082F00LogP2 := by
  have hBridge1 : q11EdgeS000G017082F00LogP2 = N3.frac (14045962228470006857521851488091271150564081) (26098775848613916855420198328480554817214917767921) := rfl
  have hBridge2 : q11EdgeS000G017082F00LogP1 = N3.frac (3747794315123230833241) (5108696100632128700611161) := rfl
  have hBridge3 : q11EdgeS000G017082F00LogY = N3.frac (61219231579) (2260242487131) := rfl
  have hInt4 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61219231579 : Int) * (61219231579 : Int) * (5108696100632128700611161 : Int) = (3747794315123230833241 : Int) * 2260242487131 * 2260242487131 := rfl
  have hBridge8 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) = N3.frac (3747794315123230833241) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F00LogY ^ 2) = (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) := pow_two q11EdgeS000G017082F00LogY
  have hBridge10 : (q11EdgeS000G017082F00LogY ^ 2) = N3.frac (3747794315123230833241) (5108696100632128700611161) := hBridge9.trans hBridge8
  have hInt11 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26098775848613916855420198328480554817214917767921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3747794315123230833241 : Int) * (3747794315123230833241 : Int) * (26098775848613916855420198328480554817214917767921 : Int) = (14045962228470006857521851488091271150564081 : Int) * 5108696100632128700611161 * 5108696100632128700611161 := rfl
  have hBridge15 : (q11EdgeS000G017082F00LogP1 * (q11EdgeS000G017082F00LogY ^ 2)) = N3.frac (14045962228470006857521851488091271150564081) (26098775848613916855420198328480554817214917767921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26098775848613916855420198328480554817214917767921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26098775848613916855420198328480554817214917767921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14045962228470006857521851488091271150564081 : Int) * 26098775848613916855420198328480554817214917767921 = (14045962228470006857521851488091271150564081 : Int) * 26098775848613916855420198328480554817214917767921 := rfl
  have hBridge19 : (q11EdgeS000G017082F00LogP1 * (q11EdgeS000G017082F00LogY ^ 2)) = q11EdgeS000G017082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F00LogY ^ 2) 1 q11EdgeS000G017082F00LogP1 q11EdgeS000G017082F00LogP2 q11EdgeS000G017082F00LogP1_exact hBridge19
theorem q11EdgeS000G017082F00LogP3_exact : (q11EdgeS000G017082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082F00LogP3 := by
  have hBridge1 : q11EdgeS000G017082F00LogP3 = N3.frac (52641377390295518477717382152972157946450114947542391468795416521) (133330714409085892709735697072074717282942113185316025759986689790660366281) := rfl
  have hBridge2 : q11EdgeS000G017082F00LogP2 = N3.frac (14045962228470006857521851488091271150564081) (26098775848613916855420198328480554817214917767921) := rfl
  have hBridge3 : q11EdgeS000G017082F00LogY = N3.frac (61219231579) (2260242487131) := rfl
  have hInt4 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61219231579 : Int) * (61219231579 : Int) * (5108696100632128700611161 : Int) = (3747794315123230833241 : Int) * 2260242487131 * 2260242487131 := rfl
  have hBridge8 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) = N3.frac (3747794315123230833241) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F00LogY ^ 2) = (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) := pow_two q11EdgeS000G017082F00LogY
  have hBridge10 : (q11EdgeS000G017082F00LogY ^ 2) = N3.frac (3747794315123230833241) (5108696100632128700611161) := hBridge9.trans hBridge8
  have hInt11 : (26098775848613916855420198328480554817214917767921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133330714409085892709735697072074717282942113185316025759986689790660366281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14045962228470006857521851488091271150564081 : Int) * (3747794315123230833241 : Int) * (133330714409085892709735697072074717282942113185316025759986689790660366281 : Int) = (52641377390295518477717382152972157946450114947542391468795416521 : Int) * 26098775848613916855420198328480554817214917767921 * 5108696100632128700611161 := rfl
  have hBridge15 : (q11EdgeS000G017082F00LogP2 * (q11EdgeS000G017082F00LogY ^ 2)) = N3.frac (52641377390295518477717382152972157946450114947542391468795416521) (133330714409085892709735697072074717282942113185316025759986689790660366281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133330714409085892709735697072074717282942113185316025759986689790660366281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133330714409085892709735697072074717282942113185316025759986689790660366281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52641377390295518477717382152972157946450114947542391468795416521 : Int) * 133330714409085892709735697072074717282942113185316025759986689790660366281 = (52641377390295518477717382152972157946450114947542391468795416521 : Int) * 133330714409085892709735697072074717282942113185316025759986689790660366281 := rfl
  have hBridge19 : (q11EdgeS000G017082F00LogP2 * (q11EdgeS000G017082F00LogY ^ 2)) = q11EdgeS000G017082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F00LogY ^ 2) 2 q11EdgeS000G017082F00LogP2 q11EdgeS000G017082F00LogP3 q11EdgeS000G017082F00LogP2_exact hBridge19
theorem q11EdgeS000G017082F00LogP4_exact : (q11EdgeS000G017082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082F00LogP4 := by
  have hBridge1 : q11EdgeS000G017082F00LogP4 = N3.frac (197289054923606121119526713818828738799407796779910805091281839841330347143444487374561) (681146100796193075902218453958805573900108145852782544539990401474734255498488838897882144816662241) := rfl
  have hBridge2 : q11EdgeS000G017082F00LogP3 = N3.frac (52641377390295518477717382152972157946450114947542391468795416521) (133330714409085892709735697072074717282942113185316025759986689790660366281) := rfl
  have hBridge3 : q11EdgeS000G017082F00LogY = N3.frac (61219231579) (2260242487131) := rfl
  have hInt4 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61219231579 : Int) * (61219231579 : Int) * (5108696100632128700611161 : Int) = (3747794315123230833241 : Int) * 2260242487131 * 2260242487131 := rfl
  have hBridge8 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) = N3.frac (3747794315123230833241) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F00LogY ^ 2) = (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) := pow_two q11EdgeS000G017082F00LogY
  have hBridge10 : (q11EdgeS000G017082F00LogY ^ 2) = N3.frac (3747794315123230833241) (5108696100632128700611161) := hBridge9.trans hBridge8
  have hInt11 : (133330714409085892709735697072074717282942113185316025759986689790660366281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (681146100796193075902218453958805573900108145852782544539990401474734255498488838897882144816662241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52641377390295518477717382152972157946450114947542391468795416521 : Int) * (3747794315123230833241 : Int) * (681146100796193075902218453958805573900108145852782544539990401474734255498488838897882144816662241 : Int) = (197289054923606121119526713818828738799407796779910805091281839841330347143444487374561 : Int) * 133330714409085892709735697072074717282942113185316025759986689790660366281 * 5108696100632128700611161 := rfl
  have hBridge15 : (q11EdgeS000G017082F00LogP3 * (q11EdgeS000G017082F00LogY ^ 2)) = N3.frac (197289054923606121119526713818828738799407796779910805091281839841330347143444487374561) (681146100796193075902218453958805573900108145852782544539990401474734255498488838897882144816662241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681146100796193075902218453958805573900108145852782544539990401474734255498488838897882144816662241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (681146100796193075902218453958805573900108145852782544539990401474734255498488838897882144816662241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (197289054923606121119526713818828738799407796779910805091281839841330347143444487374561 : Int) * 681146100796193075902218453958805573900108145852782544539990401474734255498488838897882144816662241 = (197289054923606121119526713818828738799407796779910805091281839841330347143444487374561 : Int) * 681146100796193075902218453958805573900108145852782544539990401474734255498488838897882144816662241 := rfl
  have hBridge19 : (q11EdgeS000G017082F00LogP3 * (q11EdgeS000G017082F00LogY ^ 2)) = q11EdgeS000G017082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F00LogY ^ 2) 3 q11EdgeS000G017082F00LogP3 q11EdgeS000G017082F00LogP4 q11EdgeS000G017082F00LogP3_exact hBridge19
theorem q11EdgeS000G017082F00LogP5_exact : (q11EdgeS000G017082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082F00LogP5 := by
  have hBridge1 : q11EdgeS000G017082F00LogP5 = N3.frac (739398798478725874658529049446885531930493280735353190282719540621136183249596389208895439750710256496582201) (3479768429098290461331323823215152430920209627818488224887219073841697802801840408700566475506257215839797090250712811871801) := rfl
  have hBridge2 : q11EdgeS000G017082F00LogP4 = N3.frac (197289054923606121119526713818828738799407796779910805091281839841330347143444487374561) (681146100796193075902218453958805573900108145852782544539990401474734255498488838897882144816662241) := rfl
  have hBridge3 : q11EdgeS000G017082F00LogY = N3.frac (61219231579) (2260242487131) := rfl
  have hInt4 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61219231579 : Int) * (61219231579 : Int) * (5108696100632128700611161 : Int) = (3747794315123230833241 : Int) * 2260242487131 * 2260242487131 := rfl
  have hBridge8 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) = N3.frac (3747794315123230833241) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F00LogY ^ 2) = (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) := pow_two q11EdgeS000G017082F00LogY
  have hBridge10 : (q11EdgeS000G017082F00LogY ^ 2) = N3.frac (3747794315123230833241) (5108696100632128700611161) := hBridge9.trans hBridge8
  have hInt11 : (681146100796193075902218453958805573900108145852782544539990401474734255498488838897882144816662241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3479768429098290461331323823215152430920209627818488224887219073841697802801840408700566475506257215839797090250712811871801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (197289054923606121119526713818828738799407796779910805091281839841330347143444487374561 : Int) * (3747794315123230833241 : Int) * (3479768429098290461331323823215152430920209627818488224887219073841697802801840408700566475506257215839797090250712811871801 : Int) = (739398798478725874658529049446885531930493280735353190282719540621136183249596389208895439750710256496582201 : Int) * 681146100796193075902218453958805573900108145852782544539990401474734255498488838897882144816662241 * 5108696100632128700611161 := rfl
  have hBridge15 : (q11EdgeS000G017082F00LogP4 * (q11EdgeS000G017082F00LogY ^ 2)) = N3.frac (739398798478725874658529049446885531930493280735353190282719540621136183249596389208895439750710256496582201) (3479768429098290461331323823215152430920209627818488224887219073841697802801840408700566475506257215839797090250712811871801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3479768429098290461331323823215152430920209627818488224887219073841697802801840408700566475506257215839797090250712811871801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3479768429098290461331323823215152430920209627818488224887219073841697802801840408700566475506257215839797090250712811871801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (739398798478725874658529049446885531930493280735353190282719540621136183249596389208895439750710256496582201 : Int) * 3479768429098290461331323823215152430920209627818488224887219073841697802801840408700566475506257215839797090250712811871801 = (739398798478725874658529049446885531930493280735353190282719540621136183249596389208895439750710256496582201 : Int) * 3479768429098290461331323823215152430920209627818488224887219073841697802801840408700566475506257215839797090250712811871801 := rfl
  have hBridge19 : (q11EdgeS000G017082F00LogP4 * (q11EdgeS000G017082F00LogY ^ 2)) = q11EdgeS000G017082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F00LogY ^ 2) 4 q11EdgeS000G017082F00LogP4 q11EdgeS000G017082F00LogP5 q11EdgeS000G017082F00LogP4_exact hBridge19
theorem q11EdgeS000G017082F00LogP6_exact : (q11EdgeS000G017082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082F00LogP6 := by
  have hBridge1 : q11EdgeS000G017082F00LogP6 = N3.frac (2771114613547516211522565370525588552135597086957797904339858843924272909777890932079607906646294042359807728067625973097879743441) (17777079404837224491984178097936248979033331662398189992971270056291134104325385303017139627227095125604828743206474573443335461992682025605081770961) := rfl
  have hBridge2 : q11EdgeS000G017082F00LogP5 = N3.frac (739398798478725874658529049446885531930493280735353190282719540621136183249596389208895439750710256496582201) (3479768429098290461331323823215152430920209627818488224887219073841697802801840408700566475506257215839797090250712811871801) := rfl
  have hBridge3 : q11EdgeS000G017082F00LogY = N3.frac (61219231579) (2260242487131) := rfl
  have hInt4 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61219231579 : Int) * (61219231579 : Int) * (5108696100632128700611161 : Int) = (3747794315123230833241 : Int) * 2260242487131 * 2260242487131 := rfl
  have hBridge8 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) = N3.frac (3747794315123230833241) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F00LogY ^ 2) = (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) := pow_two q11EdgeS000G017082F00LogY
  have hBridge10 : (q11EdgeS000G017082F00LogY ^ 2) = N3.frac (3747794315123230833241) (5108696100632128700611161) := hBridge9.trans hBridge8
  have hInt11 : (3479768429098290461331323823215152430920209627818488224887219073841697802801840408700566475506257215839797090250712811871801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17777079404837224491984178097936248979033331662398189992971270056291134104325385303017139627227095125604828743206474573443335461992682025605081770961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (739398798478725874658529049446885531930493280735353190282719540621136183249596389208895439750710256496582201 : Int) * (3747794315123230833241 : Int) * (17777079404837224491984178097936248979033331662398189992971270056291134104325385303017139627227095125604828743206474573443335461992682025605081770961 : Int) = (2771114613547516211522565370525588552135597086957797904339858843924272909777890932079607906646294042359807728067625973097879743441 : Int) * 3479768429098290461331323823215152430920209627818488224887219073841697802801840408700566475506257215839797090250712811871801 * 5108696100632128700611161 := rfl
  have hBridge15 : (q11EdgeS000G017082F00LogP5 * (q11EdgeS000G017082F00LogY ^ 2)) = N3.frac (2771114613547516211522565370525588552135597086957797904339858843924272909777890932079607906646294042359807728067625973097879743441) (17777079404837224491984178097936248979033331662398189992971270056291134104325385303017139627227095125604828743206474573443335461992682025605081770961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17777079404837224491984178097936248979033331662398189992971270056291134104325385303017139627227095125604828743206474573443335461992682025605081770961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17777079404837224491984178097936248979033331662398189992971270056291134104325385303017139627227095125604828743206474573443335461992682025605081770961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2771114613547516211522565370525588552135597086957797904339858843924272909777890932079607906646294042359807728067625973097879743441 : Int) * 17777079404837224491984178097936248979033331662398189992971270056291134104325385303017139627227095125604828743206474573443335461992682025605081770961 = (2771114613547516211522565370525588552135597086957797904339858843924272909777890932079607906646294042359807728067625973097879743441 : Int) * 17777079404837224491984178097936248979033331662398189992971270056291134104325385303017139627227095125604828743206474573443335461992682025605081770961 := rfl
  have hBridge19 : (q11EdgeS000G017082F00LogP5 * (q11EdgeS000G017082F00LogY ^ 2)) = q11EdgeS000G017082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F00LogY ^ 2) 5 q11EdgeS000G017082F00LogP5 q11EdgeS000G017082F00LogP6 q11EdgeS000G017082F00LogP5_exact hBridge19
def q11EdgeS000G017082F00LogPositive : QI := ⟨((1172972909539 : Rat) / 549755813888), ((293243227385 : Rat) / 137438953472)⟩
theorem q11EdgeS000G017082F00LogPositive_exact : logPos q11EdgeS000G017082F00LogArgument q11EdgeS000G017082F00LogK = q11EdgeS000G017082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082F00LogArgument q11EdgeS000G017082F00LogK q11EdgeS000G017082F00LogDown q11EdgeS000G017082F00LogUp q11EdgeS000G017082F00LogY q11EdgeS000G017082F00LogH0 q11EdgeS000G017082F00LogP6 q11EdgeS000G017082F00LogPositive
    q11EdgeS000G017082F00LogDown_exact q11EdgeS000G017082F00LogUp_exact q11EdgeS000G017082F00LogY_exact q11EdgeS000G017082F00LogH0_exact q11EdgeS000G017082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F00LogDown = N3.frac (1160730859355) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082F00LogUp = N3.frac (290182714839) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G017082F00LogY = N3.frac (61219231579) (2260242487131) := rfl
  have hBridge7 : q11EdgeS000G017082F00LogH0 = N3.frac (40607230249534864054961667863290886108143275811639660232302139806246742895220162260421934804654459882892399460577783222300204) (40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345) := rfl
  have hBridge8 : q11EdgeS000G017082F00LogP6 = N3.frac (2771114613547516211522565370525588552135597086957797904339858843924272909777890932079607906646294042359807728067625973097879743441) (17777079404837224491984178097936248979033331662398189992971270056291134104325385303017139627227095125604828743206474573443335461992682025605081770961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160730859355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160730859354 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2260242487131 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2260242487130 rfl
  have hInt15 : (0 : Int) * 2260242487131 ≤ (61219231579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61219231579 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G017082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (91759738569625616746430588628906625352864378222244102831174461733396916155772847033230902195213385355298848748050893312925136617250084195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61219231579 : Int) * (40607230249534864054961667863290886108143275811639660232302139806246742895220162260421934804654459882892399460577783222300204 : Int) * (91759738569625616746430588628906625352864378222244102831174461733396916155772847033230902195213385355298848748050893312925136617250084195 : Int) = (2485943432428048799614981328890886869694537239624437543462181633095853544116956045610726533057381506645955022916085992228457025734942116 : Int) * 2260242487131 * 40597298339480055382198777937510111694069112324549029290350889194819807699354804768173275547573000851464299386258316138504345 := rfl
  have hBridge21 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogH0) = N3.frac (2485943432428048799614981328890886869694537239624437543462181633095853544116956045610726533057381506645955022916085992228457025734942116) (91759738569625616746430588628906625352864378222244102831174461733396916155772847033230902195213385355298848748050893312925136617250084195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (91759738569625616746430588628906625352864378222244102831174461733396916155772847033230902195213385355298848748050893312925136617250084195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (91759738569625616746430588628906625352864378222244102831174461733396916155772847033230902195213385355298848748050893312925136617250084195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2485943432428048799614981328890886869694537239624437543462181633095853544116956045610726533057381506645955022916085992228457025734942116 : Int) * (91759738569625616746430588628906625352864378222244102831174461733396916155772847033230902195213385355298848748050893312925136617250084195 : Int) = (4971886864856097599229962657781773739389074479248875086924363266191707088233912091221453066114763013291910045832171984456914051469884232 : Int) * 1 * 91759738569625616746430588628906625352864378222244102831174461733396916155772847033230902195213385355298848748050893312925136617250084195 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogH0)) = N3.frac (4971886864856097599229962657781773739389074479248875086924363266191707088233912091221453066114763013291910045832171984456914051469884232) (91759738569625616746430588628906625352864378222244102831174461733396916155772847033230902195213385355298848748050893312925136617250084195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17777079404837224491984178097936248979033331662398189992971270056291134104325385303017139627227095125604828743206474573443335461992682025605081770961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40180510167914565517973306677180284290651157028768095781786058840659339321385064902191333749365267691649384959208319009741876867310710542874869047189520732002891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61219231579 : Int) * (2771114613547516211522565370525588552135597086957797904339858843924272909777890932079607906646294042359807728067625973097879743441 : Int) * (40180510167914565517973306677180284290651157028768095781786058840659339321385064902191333749365267691649384959208319009741876867310710542874869047189520732002891 : Int) = (169645507258716485673456677602371946518460433075907230505662707686371280402888878425185676500498888221353104946485852619834324047607685323339 : Int) * 2260242487131 * 17777079404837224491984178097936248979033331662398189992971270056291134104325385303017139627227095125604828743206474573443335461992682025605081770961 := rfl
  have hBridge31 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogP6) = N3.frac (169645507258716485673456677602371946518460433075907230505662707686371280402888878425185676500498888221353104946485852619834324047607685323339) (40180510167914565517973306677180284290651157028768095781786058840659339321385064902191333749365267691649384959208319009741876867310710542874869047189520732002891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2260242487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (61219231579 : Int) * (61219231579 : Int) * (5108696100632128700611161 : Int) = (3747794315123230833241 : Int) * 2260242487131 * 2260242487131 := rfl
  have hBridge36 : (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) = N3.frac (3747794315123230833241) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G017082F00LogY ^ 2) = (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogY) := pow_two q11EdgeS000G017082F00LogY
  have hBridge38 : (q11EdgeS000G017082F00LogY ^ 2) = N3.frac (3747794315123230833241) (5108696100632128700611161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5108696100632128700611161 - (3747794315123230833241 : Int) * 1) * (5108696100632128700611161 : Int) = (5104948306317005469777920 : Int) * 1 * 5108696100632128700611161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G017082F00LogY ^ 2)) = N3.frac (5104948306317005469777920) (5108696100632128700611161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40180510167914565517973306677180284290651157028768095781786058840659339321385064902191333749365267691649384959208319009741876867310710542874869047189520732002891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5108696100632128700611161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40151033314208699511073659307450232771221504721723951054805429220585305539321306333472668341323401723814496993324051588948621780085651598073181346669998395883520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5104948306317005469777920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (169645507258716485673456677602371946518460433075907230505662707686371280402888878425185676500498888221353104946485852619834324047607685323339 : Int) * 5108696100632128700611161 * (40151033314208699511073659307450232771221504721723951054805429220585305539321306333472668341323401723814496993324051588948621780085651598073181346669998395883520 : Int) = (169645507258716485673456677602371946518460433075907230505662707686371280402888878425185676500498888221353104946485852619834324047607685323339 : Int) * 40180510167914565517973306677180284290651157028768095781786058840659339321385064902191333749365267691649384959208319009741876867310710542874869047189520732002891 * (5104948306317005469777920 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogP6) / ((1 : Rat) - (q11EdgeS000G017082F00LogY ^ 2))) = N3.frac (169645507258716485673456677602371946518460433075907230505662707686371280402888878425185676500498888221353104946485852619834324047607685323339) (40151033314208699511073659307450232771221504721723951054805429220585305539321306333472668341323401723814496993324051588948621780085651598073181346669998395883520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40151033314208699511073659307450232771221504721723951054805429220585305539321306333472668341323401723814496993324051588948621780085651598073181346669998395883520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20075516657104349755536829653725116385610752360861975527402714610292652769660653166736334170661700861907248496662025794474310890042825799036590673334999197941760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (169645507258716485673456677602371946518460433075907230505662707686371280402888878425185676500498888221353104946485852619834324047607685323339 : Int) * (20075516657104349755536829653725116385610752360861975527402714610292652769660653166736334170661700861907248496662025794474310890042825799036590673334999197941760 : Int) = (169645507258716485673456677602371946518460433075907230505662707686371280402888878425185676500498888221353104946485852619834324047607685323339 : Int) * 1 * 40151033314208699511073659307450232771221504721723951054805429220585305539321306333472668341323401723814496993324051588948621780085651598073181346669998395883520 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogP6) / ((1 : Rat) - (q11EdgeS000G017082F00LogY ^ 2)))) = N3.frac (169645507258716485673456677602371946518460433075907230505662707686371280402888878425185676500498888221353104946485852619834324047607685323339) (20075516657104349755536829653725116385610752360861975527402714610292652769660653166736334170661700861907248496662025794474310890042825799036590673334999197941760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G017082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G017082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G017082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G017082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((290182714839 : Int) * 1099511627776 - (1160730859355 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G017082F00LogUp - q11EdgeS000G017082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160730859355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160730859355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160730859355 : Int) = (1 : Int) * 1099511627776 * (1160730859355 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G017082F00LogUp - q11EdgeS000G017082F00LogDown) / q11EdgeS000G017082F00LogDown) = N3.frac (1) (1160730859355) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (91759738569625616746430588628906625352864378222244102831174461733396916155772847033230902195213385355298848748050893312925136617250084195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20075516657104349755536829653725116385610752360861975527402714610292652769660653166736334170661700861907248496662025794474310890042825799036590673334999197941760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (140528616599730448288757807576075814699275266526033828691819002272048569387624572167154339194631906033350739476634180561320176230299780593256134713344994385592320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4971886864856097599229962657781773739389074479248875086924363266191707088233912091221453066114763013291910045832171984456914051469884232 : Int) * 20075516657104349755536829653725116385610752360861975527402714610292652769660653166736334170661700861907248496662025794474310890042825799036590673334999197941760 - (169645507258716485673456677602371946518460433075907230505662707686371280402888878425185676500498888221353104946485852619834324047607685323339 : Int) * 91759738569625616746430588628906625352864378222244102831174461733396916155772847033230902195213385355298848748050893312925136617250084195) * (140528616599730448288757807576075814699275266526033828691819002272048569387624572167154339194631906033350739476634180561320176230299780593256134713344994385592320 : Int) = (7614367628984070510083294001533638809529336698502763909425547040295891573562434051181183866074503206738955133902441888542187331908790121508800040044841347663859 : Int) * 91759738569625616746430588628906625352864378222244102831174461733396916155772847033230902195213385355298848748050893312925136617250084195 * 20075516657104349755536829653725116385610752360861975527402714610292652769660653166736334170661700861907248496662025794474310890042825799036590673334999197941760 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogP6) / ((1 : Rat) - (q11EdgeS000G017082F00LogY ^ 2))))) = N3.frac (7614367628984070510083294001533638809529336698502763909425547040295891573562434051181183866074503206738955133902441888542187331908790121508800040044841347663859) (140528616599730448288757807576075814699275266526033828691819002272048569387624572167154339194631906033350739476634180561320176230299780593256134713344994385592320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G017082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (140528616599730448288757807576075814699275266526033828691819002272048569387624572167154339194631906033350739476634180561320176230299780593256134713344994385592320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (13401853237126393154979496724708157987525488522151358479673290469364983500254113404002603454077902415595125148452203804142015097646692332578290435156344832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7614367628984070510083294001533638809529336698502763909425547040295891573562434051181183866074503206738955133902441888542187331908790121508800040044841347663859 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 140528616599730448288757807576075814699275266526033828691819002272048569387624572167154339194631906033350739476634180561320176230299780593256134713344994385592320) * (13401853237126393154979496724708157987525488522151358479673290469364983500254113404002603454077902415595125148452203804142015097646692332578290435156344832000000000000000000000 : Int) = (28594533041120732936495330714424726892645443944226945543114023514184699854575034897699989909834926770788393766320091547412960782403448009858321028488585429279661097898355320707 : Int) * 140528616599730448288757807576075814699275266526033828691819002272048569387624572167154339194631906033350739476634180561320176230299780593256134713344994385592320 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogP6) / ((1 : Rat) - (q11EdgeS000G017082F00LogY ^ 2))))) + ((q11EdgeS000G017082F00LogK : Rat) * L2.lo)) = N3.frac (28594533041120732936495330714424726892645443944226945543114023514184699854575034897699989909834926770788393766320091547412960782403448009858321028488585429279661097898355320707) (13401853237126393154979496724708157987525488522151358479673290469364983500254113404002603454077902415595125148452203804142015097646692332578290435156344832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (91759738569625616746430588628906625352864378222244102831174461733396916155772847033230902195213385355298848748050893312925136617250084195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20075516657104349755536829653725116385610752360861975527402714610292652769660653166736334170661700861907248496662025794474310890042825799036590673334999197941760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28105723319946089657751561515215162939855053305206765738363800454409713877524914433430867838926381206670147895326836112264035246059956118651226942668998877118464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4971886864856097599229962657781773739389074479248875086924363266191707088233912091221453066114763013291910045832171984456914051469884232 : Int) * 20075516657104349755536829653725116385610752360861975527402714610292652769660653166736334170661700861907248496662025794474310890042825799036590673334999197941760 + (169645507258716485673456677602371946518460433075907230505662707686371280402888878425185676500498888221353104946485852619834324047607685323339 : Int) * 91759738569625616746430588628906625352864378222244102831174461733396916155772847033230902195213385355298848748050893312925136617250084195) * (28105723319946089657751561515215162939855053305206765738363800454409713877524914433430867838926381206670147895326836112264035246059956118651226942668998877118464 : Int) = (1522873525796814102491666220631133921791546036987194232136798620671718560128342391758076358342989500938310920981885264728226160231918411637296115342269788438121 : Int) * 91759738569625616746430588628906625352864378222244102831174461733396916155772847033230902195213385355298848748050893312925136617250084195 * 20075516657104349755536829653725116385610752360861975527402714610292652769660653166736334170661700861907248496662025794474310890042825799036590673334999197941760 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogP6) / ((1 : Rat) - (q11EdgeS000G017082F00LogY ^ 2))))) = N3.frac (1522873525796814102491666220631133921791546036987194232136798620671718560128342391758076358342989500938310920981885264728226160231918411637296115342269788438121) (28105723319946089657751561515215162939855053305206765738363800454409713877524914433430867838926381206670147895326836112264035246059956118651226942668998877118464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (28105723319946089657751561515215162939855053305206765738363800454409713877524914433430867838926381206670147895326836112264035246059956118651226942668998877118464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160730859355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (140528616599730448288757807576075814699275266526033828691819002272048569387624572167154339194631906033350739476634180561320176230299780593256134713344994385592320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1522873525796814102491666220631133921791546036987194232136798620671718560128342391758076358342989500938310920981885264728226160231918411637296115342269788438121 : Int) * 1160730859355 + (1 : Int) * 28105723319946089657751561515215162939855053305206765738363800454409713877524914433430867838926381206670147895326836112264035246059956118651226942668998877118464) * (140528616599730448288757807576075814699275266526033828691819002272048569387624572167154339194631906033350739476634180561320176230299780593256134713344994385592320 : Int) = (7614367629105139591881118229291400594807130536514577844143959989673218435687705397779580666219918978656103550166628160393820710056134334548952363536289942910989 : Int) * 28105723319946089657751561515215162939855053305206765738363800454409713877524914433430867838926381206670147895326836112264035246059956118651226942668998877118464 * 1160730859355 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogP6) / ((1 : Rat) - (q11EdgeS000G017082F00LogY ^ 2))))) + ((q11EdgeS000G017082F00LogUp - q11EdgeS000G017082F00LogDown) / q11EdgeS000G017082F00LogDown)) = N3.frac (7614367629105139591881118229291400594807130536514577844143959989673218435687705397779580666219918978656103550166628160393820710056134334548952363536289942910989) (140528616599730448288757807576075814699275266526033828691819002272048569387624572167154339194631906033350739476634180561320176230299780593256134713344994385592320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G017082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (140528616599730448288757807576075814699275266526033828691819002272048569387624572167154339194631906033350739476634180561320176230299780593256134713344994385592320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (13401853237126393154979496724708157987525488522151358479673290469364983500254113404002603454077902415595125148452203804142015097646692332578290435156344832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7614367629105139591881118229291400594807130536514577844143959989673218435687705397779580666219918978656103550166628160393820710056134334548952363536289942910989 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 140528616599730448288757807576075814699275266526033828691819002272048569387624572167154339194631906033350739476634180561320176230299780593256134713344994385592320) * (13401853237126393154979496724708157987525488522151358479673290469364983500254113404002603454077902415595125148452203804142015097646692332578290435156344832000000000000000000000 : Int) = (28594533041132278983917683512653653849789615397773473537157015033059385938197083118660086508298775789688178944871582520880948376681521011216745487200433491511382823757047011453 : Int) * 140528616599730448288757807576075814699275266526033828691819002272048569387624572167154339194631906033350739476634180561320176230299780593256134713344994385592320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogP6) / ((1 : Rat) - (q11EdgeS000G017082F00LogY ^ 2))))) + ((q11EdgeS000G017082F00LogUp - q11EdgeS000G017082F00LogDown) / q11EdgeS000G017082F00LogDown)) + ((q11EdgeS000G017082F00LogK : Rat) * L2.hi)) = N3.frac (28594533041132278983917683512653653849789615397773473537157015033059385938197083118660086508298775789688178944871582520880948376681521011216745487200433491511382823757047011453) (13401853237126393154979496724708157987525488522151358479673290469364983500254113404002603454077902415595125148452203804142015097646692332578290435156344832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (13401853237126393154979496724708157987525488522151358479673290469364983500254113404002603454077902415595125148452203804142015097646692332578290435156344832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345945819078 : Int) * 13401853237126393154979496724708157987525488522151358479673290469364983500254113404002603454077902415595125148452203804142015097646692332578290435156344832000000000000000000000 ≤ (28594533041120732936495330714424726892645443944226945543114023514184699854575034897699989909834926770788393766320091547412960782403448009858321028488585429279661097898355320707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3650465377929472298882498602724196446674236782250158060111878582195610410535260540159063633845449645433625507236094257853864466470310708030610488063599983843951263784089157632 rfl
  have hInt114 : (28594533041120732936495330714424726892645443944226945543114023514184699854575034897699989909834926770788393766320091547412960782403448009858321028488585429279661097898355320707 : Int) * 1099511627776 < ((2345945819078 : Int)+1) * 13401853237126393154979496724708157987525488522151358479673290469364983500254113404002603454077902415595125148452203804142015097646692332578290435156344832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9751387859196920856096998121983961540851251739901200419561411887169373089718852863843539820232452770161499641216109546288150631176381624547679947092744848156048736215910842367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogP6) / ((1 : Rat) - (q11EdgeS000G017082F00LogY ^ 2))))) + ((q11EdgeS000G017082F00LogK : Rat) * L2.lo))) = N3.frac (2345945819078) 1099511627776 := root129_rdn_cert (2345945819078 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (13401853237126393154979496724708157987525488522151358479673290469364983500254113404002603454077902415595125148452203804142015097646692332578290435156344832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345945819080 : Int)-1) * 13401853237126393154979496724708157987525488522151358479673290469364983500254113404002603454077902415595125148452203804142015097646692332578290435156344832000000000000000000000 < (28594533041132278983917683512653653849789615397773473537157015033059385938197083118660086508298775789688178944871582520880948376681521011216745487200433491511382823757047011453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2943625536533093292338970417410585658923711143460435822907311677123320301281879655343756040570937515707142428341758065370158676982754184448087094498957253798083513644144918527 rfl
  have hInt118 : (28594533041132278983917683512653653849789615397773473537157015033059385938197083118660086508298775789688178944871582520880948376681521011216745487200433491511382823757047011453 : Int) * 1099511627776 ≤ (2345945819080 : Int) * 13401853237126393154979496724708157987525488522151358479673290469364983500254113404002603454077902415595125148452203804142015097646692332578290435156344832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10458227700593299862640526307297572328601777378690922656765978792241663198972233748658847413506964899887982720110445738771856420663938148130203340657387578201916486355855081472 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogP6) / ((1 : Rat) - (q11EdgeS000G017082F00LogY ^ 2))))) + ((q11EdgeS000G017082F00LogUp - q11EdgeS000G017082F00LogDown) / q11EdgeS000G017082F00LogDown)) + ((q11EdgeS000G017082F00LogK : Rat) * L2.hi))) = N3.frac (2345945819080) 1099511627776 := root129_rup_cert (2345945819080 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G017082F00LogPositive.lo = N3.frac (1172972909539) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G017082F00LogPositive.hi = N3.frac (293243227385) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345945819078 : Int) * 549755813888 = (1172972909539 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogP6) / ((1 : Rat) - (q11EdgeS000G017082F00LogY ^ 2))))) + ((q11EdgeS000G017082F00LogK : Rat) * L2.lo))) = q11EdgeS000G017082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345945819080 : Int) * 137438953472 = (293243227385 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082F00LogY * q11EdgeS000G017082F00LogP6) / ((1 : Rat) - (q11EdgeS000G017082F00LogY ^ 2))))) + ((q11EdgeS000G017082F00LogUp - q11EdgeS000G017082F00LogDown) / q11EdgeS000G017082F00LogDown)) + ((q11EdgeS000G017082F00LogK : Rat) * L2.hi))) = q11EdgeS000G017082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G017082F00LogValue : QI := ⟨((1172972909539 : Rat) / 549755813888), ((293243227385 : Rat) / 137438953472)⟩
theorem q11EdgeS000G017082F00LogValue_exact : logI q11EdgeS000G017082F00LogArgument = q11EdgeS000G017082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082F00LogArgument q11EdgeS000G017082F00LogK q11EdgeS000G017082F00LogPositive q11EdgeS000G017082F00LogValue q11EdgeS000G017082F00LogK_exact q11EdgeS000G017082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F00LogArgument = N3.frac (13200737833842113554875612672854723077920121) (1563063115207179488583807040719528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563063115207179488583807040719528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563063115207179488583807040719528024999999 rfl
  have hInt7 : (0 : Int) * 1563063115207179488583807040719528025000000 < (13200737833842113554875612672854723077920121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13200737833842113554875612672854723077920120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082F00LogPositive.lo = N3.frac (1172972909539) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G017082F00LogPositive.hi = N3.frac (293243227385) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G017082F00LogValue.lo = N3.frac (1172972909539) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G017082F00LogValue.hi = N3.frac (293243227385) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1172972909539 : Int) * 549755813888 = (1172972909539 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G017082F00LogPositive.lo = q11EdgeS000G017082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (293243227385 : Int) * 137438953472 = (293243227385 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G017082F00LogPositive.hi = q11EdgeS000G017082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082F00AtanMagnitude : Rat := ((3633078783982114639989 : Rat) / 38423732525000000000)
def q11EdgeS000G017082F00AtanReduced : Rat := ((38423732525000000000 : Rat) / 3633078783982114639989)
def q11EdgeS000G017082F00AtanRatio : Rat := ((38423732525000000000 : Rat) / 3633078783982114639989)
def q11EdgeS000G017082F00AtanDown : Rat := ((11628523135 : Rat) / 1099511627776)
def q11EdgeS000G017082F00AtanUp : Rat := ((90847837 : Rat) / 8589934592)
def q11EdgeS000G017082F00AtanIndex : Nat := 0
theorem q11EdgeS000G017082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082F00AtanArgument = q11EdgeS000G017082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082F00AtanArgument = N3.frac (3633078783982114639989) (38423732525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (0 : Int) * 38423732525000000000 ≤ (3633078783982114639989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633078783982114639989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082F00AtanMagnitude = N3.frac (3633078783982114639989) (38423732525000000000) := rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633078783982114639989 : Int) * 38423732525000000000 = (3633078783982114639989 : Int) * 38423732525000000000 := rfl
  have hBridge11 : q11EdgeS000G017082F00AtanArgument = q11EdgeS000G017082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082F00AtanMagnitude = q11EdgeS000G017082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G017082F00AtanMagnitude = N3.frac (3633078783982114639989) (38423732525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (1 : Int) * 38423732525000000000 < (3633078783982114639989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3594655051457114639988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3633078783982114639989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633078783982114639989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 38423732525000000000 * (3633078783982114639989 : Int) = (38423732525000000000 : Int) * 1 * (3633078783982114639989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082F00AtanMagnitude) = N3.frac (38423732525000000000) (3633078783982114639989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082F00AtanReduced = N3.frac (38423732525000000000) (3633078783982114639989) := rfl
  have hInt14 : (3633078783982114639989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3633078783982114639989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (38423732525000000000 : Int) * 3633078783982114639989 = (38423732525000000000 : Int) * 3633078783982114639989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082F00AtanMagnitude) = q11EdgeS000G017082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082F00AtanIndex_exact : atIdx q11EdgeS000G017082F00AtanReduced = q11EdgeS000G017082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G017082F00AtanReduced = N3.frac (38423732525000000000) (3633078783982114639989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3633078783982114639989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3633078783982114639988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (38423732525000000000 : Int) * 8 < (1 : Int) * 3633078783982114639989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3325688923782114639988 rfl
  have hBridge13 : q11EdgeS000G017082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082F00AtanIndex]
theorem q11EdgeS000G017082F00AtanRatio_exact : (q11EdgeS000G017082F00AtanReduced - (q11EdgeS000G017082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082F00AtanReduced * ((q11EdgeS000G017082F00AtanIndex : Rat) / 4)) = q11EdgeS000G017082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G017082F00AtanReduced = N3.frac (38423732525000000000) (3633078783982114639989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3633078783982114639989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3633078783982114639989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((38423732525000000000 : Int) * 1 - (0 : Int) * 3633078783982114639989) * (3633078783982114639989 : Int) = (38423732525000000000 : Int) * 3633078783982114639989 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082F00AtanReduced - ((q11EdgeS000G017082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (38423732525000000000) (3633078783982114639989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3633078783982114639989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38423732525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3633078783982114639989 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082F00AtanReduced * ((q11EdgeS000G017082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082F00AtanReduced * ((q11EdgeS000G017082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3633078783982114639989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3633078783982114639989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38423732525000000000 : Int) * 1 * (3633078783982114639989 : Int) = (38423732525000000000 : Int) * 3633078783982114639989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082F00AtanReduced - ((q11EdgeS000G017082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082F00AtanReduced * ((q11EdgeS000G017082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38423732525000000000) (3633078783982114639989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082F00AtanRatio = N3.frac (38423732525000000000) (3633078783982114639989) := rfl
  have hInt35 : (3633078783982114639989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3633078783982114639989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38423732525000000000 : Int) * 3633078783982114639989 = (38423732525000000000 : Int) * 3633078783982114639989 := rfl
  have hBridge38 : ((q11EdgeS000G017082F00AtanReduced - ((q11EdgeS000G017082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082F00AtanReduced * ((q11EdgeS000G017082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082F00AtanDown_exact : rdn q11EdgeS000G017082F00AtanRatio = q11EdgeS000G017082F00AtanDown := by
  have hBridge1 : q11EdgeS000G017082F00AtanRatio = N3.frac (38423732525000000000) (3633078783982114639989) := rfl
  have hInt2 : 0 < (3633078783982114639989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11628523135 : Int) * 3633078783982114639989 ≤ (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2978697097065717354485 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 < ((11628523135 : Int)+1) * 3633078783982114639989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654381686916397285503 rfl
  have hBridge5 : (rdn q11EdgeS000G017082F00AtanRatio) = N3.frac (11628523135) 1099511627776 := root129_rdn_cert (11628523135 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082F00AtanDown = N3.frac (11628523135) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11628523135 : Int) * 1099511627776 = (11628523135 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082F00AtanRatio) = q11EdgeS000G017082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082F00AtanUp_exact : rup q11EdgeS000G017082F00AtanRatio = q11EdgeS000G017082F00AtanUp := by
  have hBridge1 : q11EdgeS000G017082F00AtanRatio = N3.frac (38423732525000000000) (3633078783982114639989) := rfl
  have hInt2 : 0 < (3633078783982114639989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11628523136 : Int)-1) * 3633078783982114639989 < (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2978697097065717354484 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 ≤ (11628523136 : Int) * 3633078783982114639989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 654381686916397285504 rfl
  have hBridge5 : (rup q11EdgeS000G017082F00AtanRatio) = N3.frac (11628523136) 1099511627776 := root129_rup_cert (11628523136 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082F00AtanUp = N3.frac (90847837) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11628523136 : Int) * 8589934592 = (90847837 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082F00AtanRatio) = q11EdgeS000G017082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082F00AtanH0 : Rat := ((1789432449426697882590620793565682052777506823792224729759968279384260357261141785364941627824168593639366284015477301030593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G017082F00AtanH1 : Rat := ((493379893968491962837836570013332867402095194083663068930863989847822941668151692631989282715563071 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G017082F00AtanH2 : Rat := ((1224327198551769772315313246024108108340992270083462461497032547264517245893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G017082F00AtanH3 : Rat := ((144676075747224186101731324821342486495406910388799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G017082F00AtanH4 : Rat := ((13296967012808209849713911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G017082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082F00AtanP1 : Rat := ((135222550301230228225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G017082F00AtanP2 : Rat := ((18285138109968739286072597896485586650625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G017082F00AtanP3 : Rat := ((2472563007840189672539444655446589293420479785940782088890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G017082F00AtanP4 : Rat := ((334346275700631159156841481279704121933948081033259319862057918565265205812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G017082F00AtanP5 : Rat := ((45211156083957586886123850893780512589451728795560368867962618733743484883877195688262389615712890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G017082F00AtanP6 : Rat := ((6113567827739725856074867892604134743002139910022131749973972890716129603818538747993010672978482715808657839043212890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G017082F00AtanH6_exact : hsum (-q11EdgeS000G017082F00AtanDown ^ 2) 6 0 = q11EdgeS000G017082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G017082F00AtanDown = N3.frac (11628523135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11628523135 : Int) * (11628523135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (135222550301230228225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F00AtanDown ^ 2) = (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) := pow_two q11EdgeS000G017082F00AtanDown
  have hBridge8 : (q11EdgeS000G017082F00AtanDown ^ 2) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F00AtanDown ^ 2)) = N3.frac (-135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082F00AtanH5_exact : hsum (-q11EdgeS000G017082F00AtanDown ^ 2) 5 1 = q11EdgeS000G017082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G017082F00AtanDown = N3.frac (11628523135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11628523135 : Int) * (11628523135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (135222550301230228225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F00AtanDown ^ 2) = (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) := pow_two q11EdgeS000G017082F00AtanDown
  have hBridge8 : (q11EdgeS000G017082F00AtanDown ^ 2) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F00AtanDown ^ 2)) = N3.frac (-135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-135222550301230228225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH6)) = q11EdgeS000G017082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F00AtanDown ^ 2) 5 0 q11EdgeS000G017082F00AtanH6 q11EdgeS000G017082F00AtanH5 q11EdgeS000G017082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dc786e96df50b8fc : q11EdgeS000G017082F00AtanH4 = N3.frac (13296967012808209849713911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F00AtanH4_exact : hsum (-q11EdgeS000G017082F00AtanDown ^ 2) 4 2 = q11EdgeS000G017082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G017082F00AtanDown = N3.frac (11628523135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11628523135 : Int) * (11628523135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (135222550301230228225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F00AtanDown ^ 2) = (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) := pow_two q11EdgeS000G017082F00AtanDown
  have hBridge8 : (q11EdgeS000G017082F00AtanDown ^ 2) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F00AtanDown ^ 2)) = N3.frac (-135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F00AtanH4 = N3.frac (13296967012808209849713911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dc786e96df50b8fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-135222550301230228225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-135222550301230228225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH5) = N3.frac (-135222550301230228225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-135222550301230228225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296967012808209849713911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH5)) = N3.frac (13296967012808209849713911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296967012808209849713911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296967012808209849713911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH5)) = q11EdgeS000G017082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F00AtanDown ^ 2) 4 1 q11EdgeS000G017082F00AtanH5 q11EdgeS000G017082F00AtanH4 q11EdgeS000G017082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e25b9d3e0c71aff3 : q11EdgeS000G017082F00AtanH3 = N3.frac (144676075747224186101731324821342486495406910388799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F00AtanH3_exact : hsum (-q11EdgeS000G017082F00AtanDown ^ 2) 3 3 = q11EdgeS000G017082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G017082F00AtanDown = N3.frac (11628523135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11628523135 : Int) * (11628523135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (135222550301230228225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F00AtanDown ^ 2) = (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) := pow_two q11EdgeS000G017082F00AtanDown
  have hBridge8 : (q11EdgeS000G017082F00AtanDown ^ 2) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F00AtanDown ^ 2)) = N3.frac (-135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F00AtanH3 = N3.frac (144676075747224186101731324821342486495406910388799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e25b9d3e0c71aff3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F00AtanH4 = N3.frac (13296967012808209849713911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dc786e96df50b8fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-135222550301230228225 : Int) * (13296967012808209849713911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1798049790743257204781945367076064361487337975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH4) = N3.frac (-1798049790743257204781945367076064361487337975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1798049790743257204781945367076064361487337975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144676075747224186101731324821342486495406910388799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH4)) = N3.frac (144676075747224186101731324821342486495406910388799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144676075747224186101731324821342486495406910388799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144676075747224186101731324821342486495406910388799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH4)) = q11EdgeS000G017082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F00AtanDown ^ 2) 3 2 q11EdgeS000G017082F00AtanH4 q11EdgeS000G017082F00AtanH3 q11EdgeS000G017082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c4dc7e18cb8ae1c1 : q11EdgeS000G017082F00AtanH2 = N3.frac (1224327198551769772315313246024108108340992270083462461497032547264517245893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F00AtanH2_exact : hsum (-q11EdgeS000G017082F00AtanDown ^ 2) 2 4 = q11EdgeS000G017082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G017082F00AtanDown = N3.frac (11628523135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11628523135 : Int) * (11628523135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (135222550301230228225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F00AtanDown ^ 2) = (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) := pow_two q11EdgeS000G017082F00AtanDown
  have hBridge8 : (q11EdgeS000G017082F00AtanDown ^ 2) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F00AtanDown ^ 2)) = N3.frac (-135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F00AtanH2 = N3.frac (1224327198551769772315313246024108108340992270083462461497032547264517245893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c4dc7e18cb8ae1c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F00AtanH3 = N3.frac (144676075747224186101731324821342486495406910388799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e25b9d3e0c71aff3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-135222550301230228225 : Int) * (144676075747224186101731324821342486495406910388799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-19563467930113617182384398146884625490814090268295296248110046253651775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH3) = N3.frac (-19563467930113617182384398146884625490814090268295296248110046253651775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-19563467930113617182384398146884625490814090268295296248110046253651775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224327198551769772315313246024108108340992270083462461497032547264517245893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH3)) = N3.frac (1224327198551769772315313246024108108340992270083462461497032547264517245893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224327198551769772315313246024108108340992270083462461497032547264517245893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224327198551769772315313246024108108340992270083462461497032547264517245893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH3)) = q11EdgeS000G017082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F00AtanDown ^ 2) 2 3 q11EdgeS000G017082F00AtanH3 q11EdgeS000G017082F00AtanH2 q11EdgeS000G017082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d5b22d527d9f186e : q11EdgeS000G017082F00AtanH1 = N3.frac (493379893968491962837836570013332867402095194083663068930863989847822941668151692631989282715563071) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F00AtanH1_exact : hsum (-q11EdgeS000G017082F00AtanDown ^ 2) 1 5 = q11EdgeS000G017082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G017082F00AtanDown = N3.frac (11628523135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11628523135 : Int) * (11628523135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (135222550301230228225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F00AtanDown ^ 2) = (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) := pow_two q11EdgeS000G017082F00AtanDown
  have hBridge8 : (q11EdgeS000G017082F00AtanDown ^ 2) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F00AtanDown ^ 2)) = N3.frac (-135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F00AtanH1 = N3.frac (493379893968491962837836570013332867402095194083663068930863989847822941668151692631989282715563071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5b22d527d9f186e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F00AtanH2 = N3.frac (1224327198551769772315313246024108108340992270083462461497032547264517245893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c4dc7e18cb8ae1c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-135222550301230228225 : Int) * (1224327198551769772315313246024108108340992270083462461497032547264517245893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-33111329238266195413444111833671071129550580723720926902621559109814987176274423314959366785985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH2) = N3.frac (-33111329238266195413444111833671071129550580723720926902621559109814987176274423314959366785985) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-33111329238266195413444111833671071129550580723720926902621559109814987176274423314959366785985 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493379893968491962837836570013332867402095194083663068930863989847822941668151692631989282715563071 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH2)) = N3.frac (493379893968491962837836570013332867402095194083663068930863989847822941668151692631989282715563071) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493379893968491962837836570013332867402095194083663068930863989847822941668151692631989282715563071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493379893968491962837836570013332867402095194083663068930863989847822941668151692631989282715563071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH2)) = q11EdgeS000G017082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F00AtanDown ^ 2) 1 4 q11EdgeS000G017082F00AtanH2 q11EdgeS000G017082F00AtanH1 q11EdgeS000G017082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_edbf09d4c504f8db : q11EdgeS000G017082F00AtanH0 = N3.frac (1789432449426697882590620793565682052777506823792224729759968279384260357261141785364941627824168593639366284015477301030593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F00AtanH0_exact : hsum (-q11EdgeS000G017082F00AtanDown ^ 2) 0 6 = q11EdgeS000G017082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G017082F00AtanDown = N3.frac (11628523135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11628523135 : Int) * (11628523135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (135222550301230228225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F00AtanDown ^ 2) = (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) := pow_two q11EdgeS000G017082F00AtanDown
  have hBridge8 : (q11EdgeS000G017082F00AtanDown ^ 2) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F00AtanDown ^ 2)) = N3.frac (-135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F00AtanH0 = N3.frac (1789432449426697882590620793565682052777506823792224729759968279384260357261141785364941627824168593639366284015477301030593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_edbf09d4c504f8db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F00AtanH1 = N3.frac (493379893968491962837836570013332867402095194083663068930863989847822941668151692631989282715563071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5b22d527d9f186e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-135222550301230228225 : Int) * (493379893968491962837836570013332867402095194083663068930863989847822941668151692631989282715563071 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-66716087529770040931192632405176132979290638427164631678654698408444796529162513402601998966923545714614161636711878975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH1) = N3.frac (-66716087529770040931192632405176132979290638427164631678654698408444796529162513402601998966923545714614161636711878975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-66716087529770040931192632405176132979290638427164631678654698408444796529162513402601998966923545714614161636711878975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789432449426697882590620793565682052777506823792224729759968279384260357261141785364941627824168593639366284015477301030593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH1)) = N3.frac (1789432449426697882590620793565682052777506823792224729759968279384260357261141785364941627824168593639366284015477301030593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789432449426697882590620793565682052777506823792224729759968279384260357261141785364941627824168593639366284015477301030593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789432449426697882590620793565682052777506823792224729759968279384260357261141785364941627824168593639366284015477301030593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082F00AtanDown ^ 2)) * q11EdgeS000G017082F00AtanH1)) = q11EdgeS000G017082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F00AtanDown ^ 2) 0 5 q11EdgeS000G017082F00AtanH1 q11EdgeS000G017082F00AtanH0 q11EdgeS000G017082F00AtanH1_exact hBridge33
theorem q11EdgeS000G017082F00AtanP0_exact : (q11EdgeS000G017082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G017082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_79ba0efbd31add1d : q11EdgeS000G017082F00AtanP1 = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F00AtanP1_exact : (q11EdgeS000G017082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G017082F00AtanP1 = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_79ba0efbd31add1d
  have hBridge2 : q11EdgeS000G017082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082F00AtanDown = N3.frac (11628523135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11628523135 : Int) * (11628523135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (135222550301230228225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F00AtanDown ^ 2) = (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) := pow_two q11EdgeS000G017082F00AtanDown
  have hBridge10 : (q11EdgeS000G017082F00AtanDown ^ 2) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (135222550301230228225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (135222550301230228225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F00AtanP0 * (q11EdgeS000G017082F00AtanDown ^ 2)) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135222550301230228225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (135222550301230228225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F00AtanP0 * (q11EdgeS000G017082F00AtanDown ^ 2)) = q11EdgeS000G017082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F00AtanDown ^ 2) 0 q11EdgeS000G017082F00AtanP0 q11EdgeS000G017082F00AtanP1 q11EdgeS000G017082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2b2026f97587ac90 : q11EdgeS000G017082F00AtanP2 = N3.frac (18285138109968739286072597896485586650625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F00AtanP2_exact : (q11EdgeS000G017082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G017082F00AtanP2 = N3.frac (18285138109968739286072597896485586650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b2026f97587ac90
  have hBridge2 : q11EdgeS000G017082F00AtanP1 = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_79ba0efbd31add1d
  have hBridge3 : q11EdgeS000G017082F00AtanDown = N3.frac (11628523135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11628523135 : Int) * (11628523135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (135222550301230228225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F00AtanDown ^ 2) = (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) := pow_two q11EdgeS000G017082F00AtanDown
  have hBridge10 : (q11EdgeS000G017082F00AtanDown ^ 2) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135222550301230228225 : Int) * (135222550301230228225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18285138109968739286072597896485586650625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F00AtanP1 * (q11EdgeS000G017082F00AtanDown ^ 2)) = N3.frac (18285138109968739286072597896485586650625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18285138109968739286072597896485586650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18285138109968739286072597896485586650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F00AtanP1 * (q11EdgeS000G017082F00AtanDown ^ 2)) = q11EdgeS000G017082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F00AtanDown ^ 2) 1 q11EdgeS000G017082F00AtanP1 q11EdgeS000G017082F00AtanP2 q11EdgeS000G017082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8cb1febe448014a9 : q11EdgeS000G017082F00AtanP3 = N3.frac (2472563007840189672539444655446589293420479785940782088890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F00AtanP3_exact : (q11EdgeS000G017082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G017082F00AtanP3 = N3.frac (2472563007840189672539444655446589293420479785940782088890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8cb1febe448014a9
  have hBridge2 : q11EdgeS000G017082F00AtanP2 = N3.frac (18285138109968739286072597896485586650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b2026f97587ac90
  have hBridge3 : q11EdgeS000G017082F00AtanDown = N3.frac (11628523135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11628523135 : Int) * (11628523135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (135222550301230228225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F00AtanDown ^ 2) = (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) := pow_two q11EdgeS000G017082F00AtanDown
  have hBridge10 : (q11EdgeS000G017082F00AtanDown ^ 2) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18285138109968739286072597896485586650625 : Int) * (135222550301230228225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2472563007840189672539444655446589293420479785940782088890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F00AtanP2 * (q11EdgeS000G017082F00AtanDown ^ 2)) = N3.frac (2472563007840189672539444655446589293420479785940782088890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2472563007840189672539444655446589293420479785940782088890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2472563007840189672539444655446589293420479785940782088890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F00AtanP2 * (q11EdgeS000G017082F00AtanDown ^ 2)) = q11EdgeS000G017082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F00AtanDown ^ 2) 2 q11EdgeS000G017082F00AtanP2 q11EdgeS000G017082F00AtanP3 q11EdgeS000G017082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_616168b47d8559c1 : q11EdgeS000G017082F00AtanP4 = N3.frac (334346275700631159156841481279704121933948081033259319862057918565265205812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F00AtanP4_exact : (q11EdgeS000G017082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G017082F00AtanP4 = N3.frac (334346275700631159156841481279704121933948081033259319862057918565265205812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_616168b47d8559c1
  have hBridge2 : q11EdgeS000G017082F00AtanP3 = N3.frac (2472563007840189672539444655446589293420479785940782088890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8cb1febe448014a9
  have hBridge3 : q11EdgeS000G017082F00AtanDown = N3.frac (11628523135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11628523135 : Int) * (11628523135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (135222550301230228225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F00AtanDown ^ 2) = (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) := pow_two q11EdgeS000G017082F00AtanDown
  have hBridge10 : (q11EdgeS000G017082F00AtanDown ^ 2) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2472563007840189672539444655446589293420479785940782088890625 : Int) * (135222550301230228225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (334346275700631159156841481279704121933948081033259319862057918565265205812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F00AtanP3 * (q11EdgeS000G017082F00AtanDown ^ 2)) = N3.frac (334346275700631159156841481279704121933948081033259319862057918565265205812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (334346275700631159156841481279704121933948081033259319862057918565265205812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (334346275700631159156841481279704121933948081033259319862057918565265205812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F00AtanP3 * (q11EdgeS000G017082F00AtanDown ^ 2)) = q11EdgeS000G017082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F00AtanDown ^ 2) 3 q11EdgeS000G017082F00AtanP3 q11EdgeS000G017082F00AtanP4 q11EdgeS000G017082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_06b6ff6ebf57f38a : q11EdgeS000G017082F00AtanP5 = N3.frac (45211156083957586886123850893780512589451728795560368867962618733743484883877195688262389615712890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F00AtanP5_exact : (q11EdgeS000G017082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G017082F00AtanP5 = N3.frac (45211156083957586886123850893780512589451728795560368867962618733743484883877195688262389615712890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06b6ff6ebf57f38a
  have hBridge2 : q11EdgeS000G017082F00AtanP4 = N3.frac (334346275700631159156841481279704121933948081033259319862057918565265205812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_616168b47d8559c1
  have hBridge3 : q11EdgeS000G017082F00AtanDown = N3.frac (11628523135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11628523135 : Int) * (11628523135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (135222550301230228225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F00AtanDown ^ 2) = (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) := pow_two q11EdgeS000G017082F00AtanDown
  have hBridge10 : (q11EdgeS000G017082F00AtanDown ^ 2) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (334346275700631159156841481279704121933948081033259319862057918565265205812890625 : Int) * (135222550301230228225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (45211156083957586886123850893780512589451728795560368867962618733743484883877195688262389615712890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F00AtanP4 * (q11EdgeS000G017082F00AtanDown ^ 2)) = N3.frac (45211156083957586886123850893780512589451728795560368867962618733743484883877195688262389615712890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45211156083957586886123850893780512589451728795560368867962618733743484883877195688262389615712890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (45211156083957586886123850893780512589451728795560368867962618733743484883877195688262389615712890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F00AtanP4 * (q11EdgeS000G017082F00AtanDown ^ 2)) = q11EdgeS000G017082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F00AtanDown ^ 2) 4 q11EdgeS000G017082F00AtanP4 q11EdgeS000G017082F00AtanP5 q11EdgeS000G017082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_191079af1ba0bcd7 : q11EdgeS000G017082F00AtanP6 = N3.frac (6113567827739725856074867892604134743002139910022131749973972890716129603818538747993010672978482715808657839043212890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F00AtanP6_exact : (q11EdgeS000G017082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G017082F00AtanP6 = N3.frac (6113567827739725856074867892604134743002139910022131749973972890716129603818538747993010672978482715808657839043212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_191079af1ba0bcd7
  have hBridge2 : q11EdgeS000G017082F00AtanP5 = N3.frac (45211156083957586886123850893780512589451728795560368867962618733743484883877195688262389615712890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06b6ff6ebf57f38a
  have hBridge3 : q11EdgeS000G017082F00AtanDown = N3.frac (11628523135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11628523135 : Int) * (11628523135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (135222550301230228225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F00AtanDown ^ 2) = (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanDown) := pow_two q11EdgeS000G017082F00AtanDown
  have hBridge10 : (q11EdgeS000G017082F00AtanDown ^ 2) = N3.frac (135222550301230228225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45211156083957586886123850893780512589451728795560368867962618733743484883877195688262389615712890625 : Int) * (135222550301230228225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6113567827739725856074867892604134743002139910022131749973972890716129603818538747993010672978482715808657839043212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F00AtanP5 * (q11EdgeS000G017082F00AtanDown ^ 2)) = N3.frac (6113567827739725856074867892604134743002139910022131749973972890716129603818538747993010672978482715808657839043212890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6113567827739725856074867892604134743002139910022131749973972890716129603818538747993010672978482715808657839043212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6113567827739725856074867892604134743002139910022131749973972890716129603818538747993010672978482715808657839043212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F00AtanP5 * (q11EdgeS000G017082F00AtanDown ^ 2)) = q11EdgeS000G017082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F00AtanDown ^ 2) 5 q11EdgeS000G017082F00AtanP5 q11EdgeS000G017082F00AtanP6 q11EdgeS000G017082F00AtanP5_exact hBridge19
def q11EdgeS000G017082F00AtanSeries : QI := ⟨((327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965 : Rat) / (9009 * 2 ^ 520)), ((327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G017082F00AtanShifted : QI := ⟨((327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965 : Rat) / (9009 * 2 ^ 520)), ((327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G017082F00AtanPositive : QI := ⟨((4601086923415080508268685113408034862739772969419985677561921302721794266601479467883276064413553885710326301210741209307269888092234788359657161162504902454385632170306155557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4601086923417762605974946679364722279675268228326050099308024977799908687724641897373250994575167209935210784582177372224939746543823446510501982497173769556017054075078593499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G017082F00AtanValue : QI := ⟨((1715480736577 : Rat) / 1099511627776), ((1715480736579 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_12ea640d7daa7231 : q11EdgeS000G017082F00AtanSeries.lo = N3.frac (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4fe9ee48eb94dcbf : q11EdgeS000G017082F00AtanSeries.hi = N3.frac (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F00AtanSeries_exact : atser q11EdgeS000G017082F00AtanRatio = q11EdgeS000G017082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082F00AtanRatio q11EdgeS000G017082F00AtanDown q11EdgeS000G017082F00AtanUp q11EdgeS000G017082F00AtanH0 q11EdgeS000G017082F00AtanP6 q11EdgeS000G017082F00AtanSeries
    q11EdgeS000G017082F00AtanDown_exact q11EdgeS000G017082F00AtanUp_exact q11EdgeS000G017082F00AtanH0_exact q11EdgeS000G017082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F00AtanDown = N3.frac (11628523135) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082F00AtanUp = N3.frac (90847837) (8589934592) := rfl
  have hBridge6 : q11EdgeS000G017082F00AtanH0 = N3.frac (1789432449426697882590620793565682052777506823792224729759968279384260357261141785364941627824168593639366284015477301030593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_edbf09d4c504f8db
  have hBridge7 : q11EdgeS000G017082F00AtanP6 = N3.frac (6113567827739725856074867892604134743002139910022131749973972890716129603818538747993010672978482715808657839043212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_191079af1ba0bcd7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11628523135 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11628523135 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (11628523135 : Int) * (1789432449426697882590620793565682052777506823792224729759968279384260357261141785364941627824168593639366284015477301030593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (20808456636678073814360547631990592892777529108088253703132914133686015119274552487631428137077904203275784680412958493101610043269055 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanH0) = N3.frac (20808456636678073814360547631990592892777529108088253703132914133686015119274552487631428137077904203275784680412958493101610043269055) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11628523135 : Int) * (6113567827739725856074867892604134743002139910022131749973972890716129603818538747993010672978482715808657839043212890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (71091764922263096875924281581215876255657663298199177416590379407555339815662262172930659429032205617978607914613107363363037109375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanP6) = N3.frac (71091764922263096875924281581215876255657663298199177416590379407555339815662262172930659429032205617978607914613107363363037109375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (71091764922263096875924281581215876255657663298199177416590379407555339815662262172930659429032205617978607914613107363363037109375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (71091764922263096875924281581215876255657663298199177416590379407555339815662262172930659429032205617978607914613107363363037109375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanP6) / (13 : Rat)) = N3.frac (71091764922263096875924281581215876255657663298199177416590379407555339815662262172930659429032205617978607914613107363363037109375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((20808456636678073814360547631990592892777529108088253703132914133686015119274552487631428137077904203275784680412958493101610043269055 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (71091764922263096875924281581215876255657663298199177416590379407555339815662262172930659429032205617978607914613107363363037109375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanH0) - ((q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanP6) / (13 : Rat))) = N3.frac (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((20808456636678073814360547631990592892777529108088253703132914133686015119274552487631428137077904203275784680412958493101610043269055 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (71091764922263096875924281581215876255657663298199177416590379407555339815662262172930659429032205617978607914613107363363037109375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (327026446427349634613426715083223652981065437529169505708517837619960816124361121024675086773983528636577163643328988920329965632111138144145107218824513184715 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanH0) + ((q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanP6) / (13 : Rat))) = N3.frac (327026446427349634613426715083223652981065437529169505708517837619960816124361121024675086773983528636577163643328988920329965632111138144145107218824513184715) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((90847837 : Int) * 1099511627776 - (11628523135 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G017082F00AtanUp - q11EdgeS000G017082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((327026446427349634613426715083223652981065437529169505708517837619960816124361121024675086773983528636577163643328988920329965632111138144145107218824513184715 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanH0) + ((q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G017082F00AtanUp - q11EdgeS000G017082F00AtanDown)) = N3.frac (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082F00AtanSeries.lo = N3.frac (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12ea640d7daa7231
  have hBridge52 : q11EdgeS000G017082F00AtanSeries.hi = N3.frac (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fe9ee48eb94dcbf
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanH0) - ((q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanP6) / (13 : Rat))) = q11EdgeS000G017082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanH0) + ((q11EdgeS000G017082F00AtanDown * q11EdgeS000G017082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G017082F00AtanUp - q11EdgeS000G017082F00AtanDown)) = q11EdgeS000G017082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_72b387d4e5b72d6e : q11EdgeS000G017082F00AtanShifted.lo = N3.frac (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80fe251881c865e8 : q11EdgeS000G017082F00AtanShifted.hi = N3.frac (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F00AtanShifted_exact : atanS q11EdgeS000G017082F00AtanReduced = q11EdgeS000G017082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082F00AtanReduced q11EdgeS000G017082F00AtanRatio q11EdgeS000G017082F00AtanIndex q11EdgeS000G017082F00AtanSeries q11EdgeS000G017082F00AtanShifted
    q11EdgeS000G017082F00AtanIndex_exact q11EdgeS000G017082F00AtanRatio_exact q11EdgeS000G017082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F00AtanSeries.lo = N3.frac (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12ea640d7daa7231
  have hBridge5 : q11EdgeS000G017082F00AtanSeries.hi = N3.frac (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fe9ee48eb94dcbf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082F00AtanSeries.lo) = N3.frac (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082F00AtanSeries.hi) = N3.frac (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082F00AtanShifted.lo = N3.frac (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72b387d4e5b72d6e
  have hBridge17 : q11EdgeS000G017082F00AtanShifted.hi = N3.frac (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80fe251881c865e8
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082F00AtanSeries.lo) = q11EdgeS000G017082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082F00AtanSeries.hi) = q11EdgeS000G017082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_712aa1757115610f : q11EdgeS000G017082F00AtanPositive.lo = N3.frac (4601086923415080508268685113408034862739772969419985677561921302721794266601479467883276064413553885710326301210741209307269888092234788359657161162504902454385632170306155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f3c3bbd5a6b8059 : q11EdgeS000G017082F00AtanPositive.hi = N3.frac (4601086923417762605974946679364722279675268228326050099308024977799908687724641897373250994575167209935210784582177372224939746543823446510501982497173769556017054075078593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F00AtanPositive_exact : atanP q11EdgeS000G017082F00AtanMagnitude = q11EdgeS000G017082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082F00AtanMagnitude q11EdgeS000G017082F00AtanReduced q11EdgeS000G017082F00AtanShifted q11EdgeS000G017082F00AtanPositive
    q11EdgeS000G017082F00AtanReduced_exact q11EdgeS000G017082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F00AtanMagnitude = N3.frac (3633078783982114639989) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (1 : Int) * 38423732525000000000 < (3633078783982114639989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3594655051457114639988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082F00AtanShifted.lo = N3.frac (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72b387d4e5b72d6e
  have hBridge24 : q11EdgeS000G017082F00AtanShifted.hi = N3.frac (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80fe251881c865e8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (327026446455473467303223489095740462424272072777658626375786562718050961173626095019702355245647366319076162811507869742802717897776228957039815381148881380299 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4601086923415080508268685113408034862739772969419985677561921302721794266601479467883276064413553885710326301210741209307269888092234788359657161162504902454385632170306155557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082F00AtanShifted.hi) = N3.frac (4601086923415080508268685113408034862739772969419985677561921302721794266601479467883276064413553885710326301210741209307269888092234788359657161162504902454385632170306155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (327026446427349634613426616550037470724413167498115234143313347278439484820301221630409227902282544128681791961435020281692979113760568490378301597655079590965 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4601086923417762605974946679364722279675268228326050099308024977799908687724641897373250994575167209935210784582177372224939746543823446510501982497173769556017054075078593499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082F00AtanShifted.lo) = N3.frac (4601086923417762605974946679364722279675268228326050099308024977799908687724641897373250994575167209935210784582177372224939746543823446510501982497173769556017054075078593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082F00AtanPositive.lo = N3.frac (4601086923415080508268685113408034862739772969419985677561921302721794266601479467883276064413553885710326301210741209307269888092234788359657161162504902454385632170306155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_712aa1757115610f
  have hBridge46 : q11EdgeS000G017082F00AtanPositive.hi = N3.frac (4601086923417762605974946679364722279675268228326050099308024977799908687724641897373250994575167209935210784582177372224939746543823446510501982497173769556017054075078593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f3c3bbd5a6b8059
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4601086923415080508268685113408034862739772969419985677561921302721794266601479467883276064413553885710326301210741209307269888092234788359657161162504902454385632170306155557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4601086923415080508268685113408034862739772969419985677561921302721794266601479467883276064413553885710326301210741209307269888092234788359657161162504902454385632170306155557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082F00AtanShifted.hi) = q11EdgeS000G017082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4601086923417762605974946679364722279675268228326050099308024977799908687724641897373250994575167209935210784582177372224939746543823446510501982497173769556017054075078593499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4601086923417762605974946679364722279675268228326050099308024977799908687724641897373250994575167209935210784582177372224939746543823446510501982497173769556017054075078593499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082F00AtanShifted.lo) = q11EdgeS000G017082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082F00AtanValue_exact : atanI q11EdgeS000G017082F00AtanArgument = q11EdgeS000G017082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082F00AtanArgument q11EdgeS000G017082F00AtanMagnitude q11EdgeS000G017082F00AtanPositive q11EdgeS000G017082F00AtanValue
    q11EdgeS000G017082F00AtanMagnitude_exact q11EdgeS000G017082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F00AtanArgument = N3.frac (3633078783982114639989) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (0 : Int) * 38423732525000000000 ≤ (3633078783982114639989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633078783982114639989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082F00AtanPositive.lo = N3.frac (4601086923415080508268685113408034862739772969419985677561921302721794266601479467883276064413553885710326301210741209307269888092234788359657161162504902454385632170306155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_712aa1757115610f
  have hBridge10 : q11EdgeS000G017082F00AtanPositive.hi = N3.frac (4601086923417762605974946679364722279675268228326050099308024977799908687724641897373250994575167209935210784582177372224939746543823446510501982497173769556017054075078593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f3c3bbd5a6b8059
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1715480736577 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4601086923415080508268685113408034862739772969419985677561921302721794266601479467883276064413553885710326301210741209307269888092234788359657161162504902454385632170306155557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 842379291808186608477038961524857967017748309924466043936718981483776408974157925802577759630193396546022847566601494129248204540864540154757097364461860800112748749737951232 rfl
  have hInt13 : (4601086923415080508268685113408034862739772969419985677561921302721794266601479467883276064413553885710326301210741209307269888092234788359657161162504902454385632170306155557 : Int) * 1099511627776 < ((1715480736577 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2106618306845447602217843636347126109214224509355731024908778212034030528206813380691760266546213658631210966163917373842955621881323610446986573140806977599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G017082F00AtanPositive.lo) = N3.frac (1715480736577) 1099511627776 := root129_rdn_cert (1715480736577 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1715480736579 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4601086923417762605974946679364722279675268228326050099308024977799908687724641897373250994575167209935210784582177372224939746543823446510501982497173769556017054075078593499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 842379308020482690446324871216055603323228922622892945884612909874250497162347554735624602246978138661368946314798165234800794733676044814672355723772946105878453218101428223 rfl
  have hInt17 : (4601086923417762605974946679364722279675268228326050099308024977799908687724641897373250994575167209935210784582177372224939746543823446510501982497173769556017054075078593499 : Int) * 1099511627776 ≤ (1715480736579 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2106618290633151520248557726655928472908743896657304122960884283643556440018623751758713423929428916515864867415720702737403031688512105787071314781495892294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G017082F00AtanPositive.hi) = N3.frac (1715480736579) 1099511627776 := root129_rup_cert (1715480736579 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082F00AtanValue.lo = N3.frac (1715480736577) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G017082F00AtanValue.hi = N3.frac (1715480736579) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715480736577 : Int) * 1099511627776 = (1715480736577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082F00AtanPositive.lo) = q11EdgeS000G017082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715480736579 : Int) * 1099511627776 = (1715480736579 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082F00AtanPositive.hi) = q11EdgeS000G017082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082F00 : EV := ⟨⟨((266196674267 : Rat) / 1099511627776), ((266196674271 : Rat) / 1099511627776)⟩, ⟨((1172972909539 : Rat) / 1099511627776), ((293243227385 : Rat) / 274877906944)⟩, ⟨((1715480736577 : Rat) / 1099511627776), ((1715480736579 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G017082F00AtU_exact : edge q11EdgeS000G017082F00U q11EdgeS000G017082Y = q11EdgeS000G017082F00 := by
  refine q11Edge082_exact q11EdgeS000G017082F00U q11EdgeS000G017082Y q11EdgeS000G017082F00LogArgument q11EdgeS000G017082F00AtanArgument q11EdgeS000G017082F00LogValue q11EdgeS000G017082F00AtanValue q11EdgeS000G017082F00
    q11EdgeS000G017082F00LogArgument_exact q11EdgeS000G017082F00AtanArgument_exact q11EdgeS000G017082F00LogValue_exact q11EdgeS000G017082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F00U = N3.frac (3633078783982114639989) (1250225225792208805000) := rfl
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
  have hInt18 : (0 : Int) * 1250225225792208805000 ≤ (3633078783982114639989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633078783982114639989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082F00LogValue.lo = N3.frac (1172972909539) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G017082F00LogValue.hi = N3.frac (293243227385) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1172972909539 : Int) * (1099511627776 : Int) = (1172972909539 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F00LogValue.lo) = N3.frac (1172972909539) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (293243227385 : Int) * (274877906944 : Int) = (293243227385 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F00LogValue.hi) = N3.frac (293243227385) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082F00AtanValue.lo = N3.frac (1715480736577) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G017082F00AtanValue.hi = N3.frac (1715480736579) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1172972909539 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73461281763 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F00LogValue.lo) - (1 : Rat)) = N3.frac (73461281763) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3633078783982114639989 : Int) * (73461281763 : Int) * (1374637173097408642324029767680000 : Int) = (266890624217287534720799236220607 : Int) * 1250225225792208805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F00LogValue.lo) - (1 : Rat))) = N3.frac (266890624217287534720799236220607) (1374637173097408642324029767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (1715480736577 : Int) * (4295741165929402007262593024 : Int) = (205984915543826975209140625 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082F00AtanValue.lo) = N3.frac (205984915543826975209140625) (4295741165929402007262593024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((266890624217287534720799236220607 : Int) * 4295741165929402007262593024 + (205984915543826975209140625 : Int) * 1374637173097408642324029767680000) * (1374637173097408642324029767680000 : Int) = (332805797191312166787724236220607 : Int) * 1374637173097408642324029767680000 * 4295741165929402007262593024 := rfl
  have hBridge57 : ((q11EdgeS000G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F00AtanValue.lo)) = N3.frac (332805797191312166787724236220607) (1374637173097408642324029767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((293243227385 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (18365320441 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F00LogValue.hi) - (1 : Rat)) = N3.frac (18365320441) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343659293274352160581007441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3633078783982114639989 : Int) * (18365320441 : Int) * (343659293274352160581007441920000 : Int) = (66722656055230153376195337715149 : Int) * 1250225225792208805000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F00LogValue.hi) - (1 : Rat))) = N3.frac (66722656055230153376195337715149) (343659293274352160581007441920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (1715480736579 : Int) * (4295741165929402007262593024 : Int) = (205984915544067123537421875 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082F00AtanValue.hi) = N3.frac (205984915544067123537421875) (4295741165929402007262593024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343659293274352160581007441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343659293274352160581007441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((66722656055230153376195337715149 : Int) * 4295741165929402007262593024 + (205984915544067123537421875 : Int) * 343659293274352160581007441920000) * (343659293274352160581007441920000 : Int) = (83201449298755523259189087715149 : Int) * 343659293274352160581007441920000 * 4295741165929402007262593024 := rfl
  have hBridge77 : ((q11EdgeS000G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F00AtanValue.hi)) = N3.frac (83201449298755523259189087715149) (343659293274352160581007441920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374637173097408642324029767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (266196674267 : Int) * 1374637173097408642324029767680000 ≤ (332805797191312166787724236220607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 788385567603818087601296514220032 rfl
  have hInt80 : (332805797191312166787724236220607 : Int) * 1099511627776 < ((266196674267 : Int)+1) * 1374637173097408642324029767680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 586251605493590554722733253459967 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F00AtanValue.lo))) = N3.frac (266196674267) 1099511627776 := root129_rdn_cert (266196674267 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343659293274352160581007441920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((266196674271 : Int)-1) * 343659293274352160581007441920000 < (83201449298755523259189087715149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185895274328450618235738205978623 rfl
  have hInt84 : (83201449298755523259189087715149 : Int) * 1099511627776 ≤ (266196674271 : Int) * 343659293274352160581007441920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157764018945901542345269235941376 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F00AtanValue.hi))) = N3.frac (266196674271) 1099511627776 := root129_rup_cert (266196674271 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082F00.g.lo = N3.frac (266196674267) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (266196674267 : Int) * 1099511627776 = (266196674267 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F00AtanValue.lo))) = q11EdgeS000G017082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082F00.g.hi = N3.frac (266196674271) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (266196674271 : Int) * 1099511627776 = (266196674271 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F00AtanValue.hi))) = q11EdgeS000G017082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082F00.l.lo = N3.frac (1172972909539) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1172972909539 : Int) * 1099511627776 = (1172972909539 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F00LogValue.lo) = q11EdgeS000G017082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082F00.l.hi = N3.frac (293243227385) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (293243227385 : Int) * 274877906944 = (293243227385 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F00LogValue.hi) = q11EdgeS000G017082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082F00.a.lo = N3.frac (1715480736577) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1715480736577 : Int) * 1099511627776 = (1715480736577 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G017082F00AtanValue.lo = q11EdgeS000G017082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082F00.a.hi = N3.frac (1715480736579) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1715480736579 : Int) * 1099511627776 = (1715480736579 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G017082F00AtanValue.hi = q11EdgeS000G017082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082F00_exact : edge (q11EdgeS000G017082X + frequencyEdge 0) q11EdgeS000G017082Y = q11EdgeS000G017082F00 := by
  rw [q11EdgeS000G017082F00U_exact]
  exact q11EdgeS000G017082F00AtU_exact

end Li2Lean.P0.Q11Data
end
