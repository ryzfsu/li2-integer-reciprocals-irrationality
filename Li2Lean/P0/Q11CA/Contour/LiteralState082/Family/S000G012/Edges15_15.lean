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
def q11EdgeS000G012082E2U : Rat := ((507752932632414200681 : Rat) / 1250114904365912845000)
def q11EdgeS000G012082E2LogArgument : Rat := ((258566253078421391749001014606988140863761 : Rat) / 1562787274117795418332975970135994025000000)
def q11EdgeS000G012082E2AtanArgument : Rat := ((507752932632414200681 : Rat) / 27444716825000000000)
theorem q11EdgeS000G012082E2U_exact : q11EdgeS000G012082X - 2 = q11EdgeS000G012082E2U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007982741364239890681 : Int) * 1 - (2 : Int) * 1250114904365912845000) * (1250114904365912845000 : Int) = (507752932632414200681 : Int) * 1250114904365912845000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082X - (2 : Rat)) = N3.frac (507752932632414200681) (1250114904365912845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082E2U = N3.frac (507752932632414200681) (1250114904365912845000) := rfl
  have hInt9 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (507752932632414200681 : Int) * 1250114904365912845000 = (507752932632414200681 : Int) * 1250114904365912845000 := rfl
  have hBridge12 : (q11EdgeS000G012082X - (2 : Rat)) = q11EdgeS000G012082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G012082E2LogArgument_exact : q11EdgeS000G012082E2U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082E2LogArgument := by
  have hBridge1 : q11EdgeS000G012082E2U = N3.frac (507752932632414200681) (1250114904365912845000) := rfl
  have hInt2 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (507752932632414200681 : Int) * (507752932632414200681 : Int) * (1562787274117795418332975970135994025000000 : Int) = (257813040596816953668376014606988140863761 : Int) * 1250114904365912845000 * 1250114904365912845000 := rfl
  have hBridge6 : (q11EdgeS000G012082E2U * q11EdgeS000G012082E2U) = N3.frac (257813040596816953668376014606988140863761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E2U ^ 2) = (q11EdgeS000G012082E2U * q11EdgeS000G012082E2U) := pow_two q11EdgeS000G012082E2U
  have hBridge8 : (q11EdgeS000G012082E2U ^ 2) = N3.frac (257813040596816953668376014606988140863761) (1562787274117795418332975970135994025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((257813040596816953668376014606988140863761 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 1562787274117795418332975970135994025000000) * (1562787274117795418332975970135994025000000 : Int) = (258566253078421391749001014606988140863761 : Int) * 1562787274117795418332975970135994025000000 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082E2U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (258566253078421391749001014606988140863761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082E2LogArgument = N3.frac (258566253078421391749001014606988140863761) (1562787274117795418332975970135994025000000) := rfl
  have hInt23 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258566253078421391749001014606988140863761 : Int) * 1562787274117795418332975970135994025000000 = (258566253078421391749001014606988140863761 : Int) * 1562787274117795418332975970135994025000000 := rfl
  have hBridge26 : ((q11EdgeS000G012082E2U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082E2AtanArgument_exact : q11EdgeS000G012082E2U / q11EdgeS000G012082Y = q11EdgeS000G012082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G012082E2U = N3.frac (507752932632414200681) (1250114904365912845000) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (507752932632414200681 : Int) * 250022980873182569 * (27444716825000000000 : Int) = (507752932632414200681 : Int) * 1250114904365912845000 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082E2U / q11EdgeS000G012082Y) = N3.frac (507752932632414200681) (27444716825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082E2AtanArgument = N3.frac (507752932632414200681) (27444716825000000000) := rfl
  have hInt10 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (507752932632414200681 : Int) * 27444716825000000000 = (507752932632414200681 : Int) * 27444716825000000000 := rfl
  have hBridge13 : (q11EdgeS000G012082E2U / q11EdgeS000G012082Y) = q11EdgeS000G012082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082E2LogK : Int := -3
def q11EdgeS000G012082E2LogDown : Rat := ((1455331030747 : Rat) / 1099511627776)
def q11EdgeS000G012082E2LogUp : Rat := ((363832757687 : Rat) / 274877906944)
def q11EdgeS000G012082E2LogY : Rat := ((355819402971 : Rat) / 2554842658523)
theorem q11EdgeS000G012082E2LogK_exact : logRed q11EdgeS000G012082E2LogArgument = q11EdgeS000G012082E2LogK := by
  have hBridge1 : q11EdgeS000G012082E2LogArgument = N3.frac (258566253078421391749001014606988140863761) (1562787274117795418332975970135994025000000) := rfl
  have hInt2 : (1562787274117795418332975970135994025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-735510146410454008067044705324869047742159 : Int) * 258566253078421391749001014606988140863761 + (121691612037133537519591082400400574604763 : Int) * 1562787274117795418332975970135994025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082E2LogArgument.num = (258566253078421391749001014606988140863761 : Int) ∧ q11EdgeS000G012082E2LogArgument.den = (1562787274117795418332975970135994025000000 : Nat) := N3.canonical hInt2 (-735510146410454008067044705324869047742159) (121691612037133537519591082400400574604763) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 258566253078421391749001014606988140863761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (258566253078421391749001014606988140863761 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 258566253078421391749001014606988140863761 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562787274117795418332975970135994025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562787274117795418332975970135994025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562787274117795418332975970135994025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195348409264724427291621996266999253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (258566253078421391749001014606988140863761 : Int) * 8 * (195348409264724427291621996266999253125000 : Int) = (258566253078421391749001014606988140863761 : Int) * 1562787274117795418332975970135994025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G012082E2LogArgument / pow2z (-3 : Int)) = N3.frac (258566253078421391749001014606988140863761) (195348409264724427291621996266999253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (195348409264724427291621996266999253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195348409264724427291621996266999253124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (258566253078421391749001014606988140863761 : Int) * 3 ≤ (4 : Int) * 195348409264724427291621996266999253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5694877823633533919484941247032589908717 rfl
  have hBridge43 : (q11EdgeS000G012082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (195348409264724427291621996266999253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195348409264724427291621996266999253124999 rfl
  have hInt46 : (2 : Int) * 195348409264724427291621996266999253125000 ≤ (258566253078421391749001014606988140863761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 385001940705815320663759051286965916341283 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G012082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G012082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 258566253078421391749001014606988140863761 : Int) - (Nat.log2 1562787274117795418332975970135994025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G012082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G012082E2LogDown_exact : rdn (q11EdgeS000G012082E2LogArgument / pow2z q11EdgeS000G012082E2LogK) = q11EdgeS000G012082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G012082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G012082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G012082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G012082E2LogArgument = N3.frac (258566253078421391749001014606988140863761) (1562787274117795418332975970135994025000000) := rfl
  have hInt11 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195348409264724427291621996266999253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (258566253078421391749001014606988140863761 : Int) * 8 * (195348409264724427291621996266999253125000 : Int) = (258566253078421391749001014606988140863761 : Int) * 1562787274117795418332975970135994025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082E2LogArgument / pow2z q11EdgeS000G012082E2LogK) = N3.frac (258566253078421391749001014606988140863761) (195348409264724427291621996266999253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (195348409264724427291621996266999253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1455331030747 : Int) * 195348409264724427291621996266999253125000 ≤ (258566253078421391749001014606988140863761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178070265177983807655274394756428925050536 rfl
  have hInt19 : (258566253078421391749001014606988140863761 : Int) * 1099511627776 < ((1455331030747 : Int)+1) * 195348409264724427291621996266999253125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17278144086740619636347601510570328074463 rfl
  have hBridge20 : (rdn (q11EdgeS000G012082E2LogArgument / pow2z q11EdgeS000G012082E2LogK)) = N3.frac (1455331030747) 1099511627776 := root129_rdn_cert (1455331030747 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G012082E2LogDown = N3.frac (1455331030747) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1455331030747 : Int) * 1099511627776 = (1455331030747 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G012082E2LogArgument / pow2z q11EdgeS000G012082E2LogK)) = q11EdgeS000G012082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G012082E2LogUp_exact : rup (q11EdgeS000G012082E2LogArgument / pow2z q11EdgeS000G012082E2LogK) = q11EdgeS000G012082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G012082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G012082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G012082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G012082E2LogArgument = N3.frac (258566253078421391749001014606988140863761) (1562787274117795418332975970135994025000000) := rfl
  have hInt18 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195348409264724427291621996266999253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (258566253078421391749001014606988140863761 : Int) * 8 * (195348409264724427291621996266999253125000 : Int) = (258566253078421391749001014606988140863761 : Int) * 1562787274117795418332975970135994025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G012082E2LogArgument / pow2z q11EdgeS000G012082E2LogK) = N3.frac (258566253078421391749001014606988140863761) (195348409264724427291621996266999253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (195348409264724427291621996266999253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1455331030748 : Int)-1) * 195348409264724427291621996266999253125000 < (258566253078421391749001014606988140863761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178070265177983807655274394756428925050535 rfl
  have hInt26 : (258566253078421391749001014606988140863761 : Int) * 1099511627776 ≤ (1455331030748 : Int) * 195348409264724427291621996266999253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17278144086740619636347601510570328074464 rfl
  have hBridge27 : (rup (q11EdgeS000G012082E2LogArgument / pow2z q11EdgeS000G012082E2LogK)) = N3.frac (1455331030748) 1099511627776 := root129_rup_cert (1455331030748 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G012082E2LogUp = N3.frac (363832757687) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1455331030748 : Int) * 274877906944 = (363832757687 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G012082E2LogArgument / pow2z q11EdgeS000G012082E2LogK)) = q11EdgeS000G012082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G012082E2LogY_exact : logCoordinate q11EdgeS000G012082E2LogDown = q11EdgeS000G012082E2LogY := by
  have hBridge1 : q11EdgeS000G012082E2LogDown = N3.frac (1455331030747) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1455331030747 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (355819402971 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082E2LogDown - (1 : Rat)) = N3.frac (355819402971) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1455331030747 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2554842658523 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082E2LogDown + (1 : Rat)) = N3.frac (2554842658523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (355819402971 : Int) * 1099511627776 * (2554842658523 : Int) = (355819402971 : Int) * 1099511627776 * (2554842658523 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082E2LogDown - (1 : Rat)) / (q11EdgeS000G012082E2LogDown + (1 : Rat))) = N3.frac (355819402971) (2554842658523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082E2LogDown = ((q11EdgeS000G012082E2LogDown - (1 : Rat)) / (q11EdgeS000G012082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082E2LogDown = N3.frac (355819402971) (2554842658523) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082E2LogY = N3.frac (355819402971) (2554842658523) := rfl
  have hInt23 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355819402971 : Int) * 2554842658523 = (355819402971 : Int) * 2554842658523 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082E2LogDown = q11EdgeS000G012082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082E2LogH0 : Rat := ((4591284301238048336767303599245234679091504174877225978572352361975301095463983290686848624066926923504496908421313099509850028 : Rat) / 4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865)
def q11EdgeS000G012082E2LogH1 : Rat := ((707081471812183140787633398780696399459527246173848542601772078044055354652894248764870462287588128129 : Rat) / 2096501880786246077302251924711361291636398658644616772149607786512436537764341858921063754874522379555)
def q11EdgeS000G012082E2LogH2 : Rat := ((21714129542301016575669076974771377046335931295564165172686959697986714636128 : Rat) / 107064546950670087920821650872591471977682591865660028852171772478119956872265)
def q11EdgeS000G012082E2LogH3 : Rat := ((475833227889858528313256384948189328957462040116935 : Rat) / 3280555286538555380488134935976648990741859475653757)
def q11EdgeS000G012082E2LogH4 : Rat := ((72938898135673324182598388 : Rat) / 646194879971078168069611371)
def q11EdgeS000G012082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082E2LogP1 : Rat := ((126607447530638883626841 : Rat) / 6527221009808870384541529)
def q11EdgeS000G012082E2LogP2 : Rat := ((16029445770223477951426504186594105510135639281 : Rat) / 42604614110890329616729025142553882996647525657841)
def q11EdgeS000G012082E2LogP3 : Rat := ((2029447214298790371559274519772234904606166946191682105639697385541321 : Rat) / 278089732339402825768367924344393433708266472378337737278368240202908978889)
def q11EdgeS000G012082E2LogP4 : Rat := ((256943131700535348306413628394150137517362680955490727107535978981438588720447474634550196961 : Rat) / 1815153143537875391603681320096416702715496674151183352510482932045399599795966977420834419804781281)
def q11EdgeS000G012082E2LogP5 : Rat := ((32530914065133565543487260562616606420561745151577394070886937201507075745015862513496252022941933737211114576230201 : Rat) / 11847905734521036464514897367491727215722862678329221298893687837638629472559085359919522389815713924056770211320945306318649)
def q11EdgeS000G012082E2LogP6 : Rat := ((4118655995625120370351264706162429407233056346094510751262971115118327865199780519598270481217975531674370323007658692589811481584198425041 : Rat) / 77333899232600705831130538456210405279119254761937932600351759525112704180429738710822227309463346783855874283239904149354499094228224433776647674321)
theorem q11EdgeS000G012082E2LogH6_exact : hsum (q11EdgeS000G012082E2LogY ^ 2) 6 0 = q11EdgeS000G012082E2LogH6 := by
  have hBridge1 : q11EdgeS000G012082E2LogY = N3.frac (355819402971) (2554842658523) := rfl
  have hInt2 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (355819402971 : Int) * (355819402971 : Int) * (6527221009808870384541529 : Int) = (126607447530638883626841 : Int) * 2554842658523 * 2554842658523 := rfl
  have hBridge6 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) = N3.frac (126607447530638883626841) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E2LogY ^ 2) = (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) := pow_two q11EdgeS000G012082E2LogY
  have hBridge8 : (q11EdgeS000G012082E2LogY ^ 2) = N3.frac (126607447530638883626841) (6527221009808870384541529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082E2LogH5_exact : hsum (q11EdgeS000G012082E2LogY ^ 2) 5 1 = q11EdgeS000G012082E2LogH5 := by
  have hBridge1 : q11EdgeS000G012082E2LogY = N3.frac (355819402971) (2554842658523) := rfl
  have hInt2 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (355819402971 : Int) * (355819402971 : Int) * (6527221009808870384541529 : Int) = (126607447530638883626841 : Int) * 2554842658523 * 2554842658523 := rfl
  have hBridge6 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) = N3.frac (126607447530638883626841) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E2LogY ^ 2) = (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) := pow_two q11EdgeS000G012082E2LogY
  have hBridge8 : (q11EdgeS000G012082E2LogY ^ 2) = N3.frac (126607447530638883626841) (6527221009808870384541529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126607447530638883626841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6527221009808870384541529 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH6)) = q11EdgeS000G012082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082E2LogY ^ 2) 5 0 q11EdgeS000G012082E2LogH6 q11EdgeS000G012082E2LogH5 q11EdgeS000G012082E2LogH6_exact hBridge32
theorem q11EdgeS000G012082E2LogH4_exact : hsum (q11EdgeS000G012082E2LogY ^ 2) 4 2 = q11EdgeS000G012082E2LogH4 := by
  have hBridge1 : q11EdgeS000G012082E2LogY = N3.frac (355819402971) (2554842658523) := rfl
  have hInt2 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (355819402971 : Int) * (355819402971 : Int) * (6527221009808870384541529 : Int) = (126607447530638883626841 : Int) * 2554842658523 * 2554842658523 := rfl
  have hBridge6 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) = N3.frac (126607447530638883626841) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E2LogY ^ 2) = (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) := pow_two q11EdgeS000G012082E2LogY
  have hBridge8 : (q11EdgeS000G012082E2LogY ^ 2) = N3.frac (126607447530638883626841) (6527221009808870384541529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E2LogH4 = N3.frac (72938898135673324182598388) (646194879971078168069611371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71799431107897574229956819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126607447530638883626841 : Int) * (1 : Int) * (71799431107897574229956819 : Int) = (126607447530638883626841 : Int) * 6527221009808870384541529 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH5) = N3.frac (126607447530638883626841) (71799431107897574229956819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71799431107897574229956819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (646194879971078168069611371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71799431107897574229956819 + (126607447530638883626841 : Int) * 9) * (646194879971078168069611371 : Int) = (72938898135673324182598388 : Int) * 9 * 71799431107897574229956819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH5)) = N3.frac (72938898135673324182598388) (646194879971078168069611371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (646194879971078168069611371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (646194879971078168069611371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72938898135673324182598388 : Int) * 646194879971078168069611371 = (72938898135673324182598388 : Int) * 646194879971078168069611371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH5)) = q11EdgeS000G012082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082E2LogY ^ 2) 4 1 q11EdgeS000G012082E2LogH5 q11EdgeS000G012082E2LogH4 q11EdgeS000G012082E2LogH5_exact hBridge32
theorem q11EdgeS000G012082E2LogH3_exact : hsum (q11EdgeS000G012082E2LogY ^ 2) 3 3 = q11EdgeS000G012082E2LogH3 := by
  have hBridge1 : q11EdgeS000G012082E2LogY = N3.frac (355819402971) (2554842658523) := rfl
  have hInt2 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (355819402971 : Int) * (355819402971 : Int) * (6527221009808870384541529 : Int) = (126607447530638883626841 : Int) * 2554842658523 * 2554842658523 := rfl
  have hBridge6 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) = N3.frac (126607447530638883626841) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E2LogY ^ 2) = (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) := pow_two q11EdgeS000G012082E2LogY
  have hBridge8 : (q11EdgeS000G012082E2LogY ^ 2) = N3.frac (126607447530638883626841) (6527221009808870384541529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E2LogH3 = N3.frac (475833227889858528313256384948189328957462040116935) (3280555286538555380488134935976648990741859475653757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082E2LogH4 = N3.frac (72938898135673324182598388) (646194879971078168069611371) := rfl
  have hInt19 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (646194879971078168069611371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (468650755219793625784019276568092712963122782236251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126607447530638883626841 : Int) * (72938898135673324182598388 : Int) * (468650755219793625784019276568092712963122782236251 : Int) = (1026067524294986075605301197156659427762751125812 : Int) * 6527221009808870384541529 * 646194879971078168069611371 := rfl
  have hBridge23 : ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH4) = N3.frac (1026067524294986075605301197156659427762751125812) (468650755219793625784019276568092712963122782236251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (468650755219793625784019276568092712963122782236251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3280555286538555380488134935976648990741859475653757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 468650755219793625784019276568092712963122782236251 + (1026067524294986075605301197156659427762751125812 : Int) * 7) * (3280555286538555380488134935976648990741859475653757 : Int) = (475833227889858528313256384948189328957462040116935 : Int) * 7 * 468650755219793625784019276568092712963122782236251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH4)) = N3.frac (475833227889858528313256384948189328957462040116935) (3280555286538555380488134935976648990741859475653757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3280555286538555380488134935976648990741859475653757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3280555286538555380488134935976648990741859475653757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (475833227889858528313256384948189328957462040116935 : Int) * 3280555286538555380488134935976648990741859475653757 = (475833227889858528313256384948189328957462040116935 : Int) * 3280555286538555380488134935976648990741859475653757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH4)) = q11EdgeS000G012082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082E2LogY ^ 2) 3 2 q11EdgeS000G012082E2LogH4 q11EdgeS000G012082E2LogH3 q11EdgeS000G012082E2LogH4_exact hBridge32
theorem q11EdgeS000G012082E2LogH2_exact : hsum (q11EdgeS000G012082E2LogY ^ 2) 2 4 = q11EdgeS000G012082E2LogH2 := by
  have hBridge1 : q11EdgeS000G012082E2LogY = N3.frac (355819402971) (2554842658523) := rfl
  have hInt2 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (355819402971 : Int) * (355819402971 : Int) * (6527221009808870384541529 : Int) = (126607447530638883626841 : Int) * 2554842658523 * 2554842658523 := rfl
  have hBridge6 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) = N3.frac (126607447530638883626841) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E2LogY ^ 2) = (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) := pow_two q11EdgeS000G012082E2LogY
  have hBridge8 : (q11EdgeS000G012082E2LogY ^ 2) = N3.frac (126607447530638883626841) (6527221009808870384541529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E2LogH2 = N3.frac (21714129542301016575669076974771377046335931295564165172686959697986714636128) (107064546950670087920821650872591471977682591865660028852171772478119956872265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082E2LogH3 = N3.frac (475833227889858528313256384948189328957462040116935) (3280555286538555380488134935976648990741859475653757) := rfl
  have hInt19 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3280555286538555380488134935976648990741859475653757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21412909390134017584164330174518294395536518373132005770434354495623991374453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126607447530638883626841 : Int) * (475833227889858528313256384948189328957462040116935 : Int) * (21412909390134017584164330174518294395536518373132005770434354495623991374453 : Int) = (60244030433399798300949360050616530159882584486431880450521040472544652335 : Int) * 6527221009808870384541529 * 3280555286538555380488134935976648990741859475653757 := rfl
  have hBridge23 : ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH3) = N3.frac (60244030433399798300949360050616530159882584486431880450521040472544652335) (21412909390134017584164330174518294395536518373132005770434354495623991374453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21412909390134017584164330174518294395536518373132005770434354495623991374453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (107064546950670087920821650872591471977682591865660028852171772478119956872265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21412909390134017584164330174518294395536518373132005770434354495623991374453 + (60244030433399798300949360050616530159882584486431880450521040472544652335 : Int) * 5) * (107064546950670087920821650872591471977682591865660028852171772478119956872265 : Int) = (21714129542301016575669076974771377046335931295564165172686959697986714636128 : Int) * 5 * 21412909390134017584164330174518294395536518373132005770434354495623991374453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH3)) = N3.frac (21714129542301016575669076974771377046335931295564165172686959697986714636128) (107064546950670087920821650872591471977682591865660028852171772478119956872265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107064546950670087920821650872591471977682591865660028852171772478119956872265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107064546950670087920821650872591471977682591865660028852171772478119956872265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21714129542301016575669076974771377046335931295564165172686959697986714636128 : Int) * 107064546950670087920821650872591471977682591865660028852171772478119956872265 = (21714129542301016575669076974771377046335931295564165172686959697986714636128 : Int) * 107064546950670087920821650872591471977682591865660028852171772478119956872265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH3)) = q11EdgeS000G012082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082E2LogY ^ 2) 2 3 q11EdgeS000G012082E2LogH3 q11EdgeS000G012082E2LogH2 q11EdgeS000G012082E2LogH3_exact hBridge32
theorem q11EdgeS000G012082E2LogH1_exact : hsum (q11EdgeS000G012082E2LogY ^ 2) 1 5 = q11EdgeS000G012082E2LogH1 := by
  have hBridge1 : q11EdgeS000G012082E2LogY = N3.frac (355819402971) (2554842658523) := rfl
  have hInt2 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (355819402971 : Int) * (355819402971 : Int) * (6527221009808870384541529 : Int) = (126607447530638883626841 : Int) * 2554842658523 * 2554842658523 := rfl
  have hBridge6 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) = N3.frac (126607447530638883626841) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E2LogY ^ 2) = (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) := pow_two q11EdgeS000G012082E2LogY
  have hBridge8 : (q11EdgeS000G012082E2LogY ^ 2) = N3.frac (126607447530638883626841) (6527221009808870384541529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E2LogH1 = N3.frac (707081471812183140787633398780696399459527246173848542601772078044055354652894248764870462287588128129) (2096501880786246077302251924711361291636398658644616772149607786512436537764341858921063754874522379555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082E2LogH2 = N3.frac (21714129542301016575669076974771377046335931295564165172686959697986714636128) (107064546950670087920821650872591471977682591865660028852171772478119956872265) := rfl
  have hInt19 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (107064546950670087920821650872591471977682591865660028852171772478119956872265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (698833960262082025767417308237120430545466219548205590716535928837478845921447286307021251624840793185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126607447530638883626841 : Int) * (21714129542301016575669076974771377046335931295564165172686959697986714636128 : Int) * (698833960262082025767417308237120430545466219548205590716535928837478845921447286307021251624840793185 : Int) = (2749170516700371673405363514525322971353675541880983961745383068858836243815654152616403554249111648 : Int) * 6527221009808870384541529 * 107064546950670087920821650872591471977682591865660028852171772478119956872265 := rfl
  have hBridge23 : ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH2) = N3.frac (2749170516700371673405363514525322971353675541880983961745383068858836243815654152616403554249111648) (698833960262082025767417308237120430545466219548205590716535928837478845921447286307021251624840793185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (698833960262082025767417308237120430545466219548205590716535928837478845921447286307021251624840793185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2096501880786246077302251924711361291636398658644616772149607786512436537764341858921063754874522379555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 698833960262082025767417308237120430545466219548205590716535928837478845921447286307021251624840793185 + (2749170516700371673405363514525322971353675541880983961745383068858836243815654152616403554249111648 : Int) * 3) * (2096501880786246077302251924711361291636398658644616772149607786512436537764341858921063754874522379555 : Int) = (707081471812183140787633398780696399459527246173848542601772078044055354652894248764870462287588128129 : Int) * 3 * 698833960262082025767417308237120430545466219548205590716535928837478845921447286307021251624840793185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH2)) = N3.frac (707081471812183140787633398780696399459527246173848542601772078044055354652894248764870462287588128129) (2096501880786246077302251924711361291636398658644616772149607786512436537764341858921063754874522379555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2096501880786246077302251924711361291636398658644616772149607786512436537764341858921063754874522379555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2096501880786246077302251924711361291636398658644616772149607786512436537764341858921063754874522379555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (707081471812183140787633398780696399459527246173848542601772078044055354652894248764870462287588128129 : Int) * 2096501880786246077302251924711361291636398658644616772149607786512436537764341858921063754874522379555 = (707081471812183140787633398780696399459527246173848542601772078044055354652894248764870462287588128129 : Int) * 2096501880786246077302251924711361291636398658644616772149607786512436537764341858921063754874522379555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH2)) = q11EdgeS000G012082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082E2LogY ^ 2) 1 4 q11EdgeS000G012082E2LogH2 q11EdgeS000G012082E2LogH1 q11EdgeS000G012082E2LogH2_exact hBridge32
theorem q11EdgeS000G012082E2LogH0_exact : hsum (q11EdgeS000G012082E2LogY ^ 2) 0 6 = q11EdgeS000G012082E2LogH0 := by
  have hBridge1 : q11EdgeS000G012082E2LogY = N3.frac (355819402971) (2554842658523) := rfl
  have hInt2 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (355819402971 : Int) * (355819402971 : Int) * (6527221009808870384541529 : Int) = (126607447530638883626841 : Int) * 2554842658523 * 2554842658523 := rfl
  have hBridge6 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) = N3.frac (126607447530638883626841) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E2LogY ^ 2) = (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) := pow_two q11EdgeS000G012082E2LogY
  have hBridge8 : (q11EdgeS000G012082E2LogY ^ 2) = N3.frac (126607447530638883626841) (6527221009808870384541529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082E2LogH0 = N3.frac (4591284301238048336767303599245234679091504174877225978572352361975301095463983290686848624066926923504496908421313099509850028) (4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082E2LogH1 = N3.frac (707081471812183140787633398780696399459527246173848542601772078044055354652894248764870462287588128129) (2096501880786246077302251924711361291636398658644616772149607786512436537764341858921063754874522379555) := rfl
  have hInt19 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2096501880786246077302251924711361291636398658644616772149607786512436537764341858921063754874522379555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126607447530638883626841 : Int) * (707081471812183140787633398780696399459527246173848542601772078044055354652894248764870462287588128129 : Int) * (4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865 : Int) = (29840593447449297929068112760919701038202043720475778498282544484428748528735427117832503987877062742640377062749156577170163 : Int) * 6527221009808870384541529 * 2096501880786246077302251924711361291636398658644616772149607786512436537764341858921063754874522379555 := rfl
  have hBridge23 : ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH1) = N3.frac (29840593447449297929068112760919701038202043720475778498282544484428748528735427117832503987877062742640377062749156577170163) (4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865 + (29840593447449297929068112760919701038202043720475778498282544484428748528735427117832503987877062742640377062749156577170163 : Int) * 1) * (4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865 : Int) = (4591284301238048336767303599245234679091504174877225978572352361975301095463983290686848624066926923504496908421313099509850028 : Int) * 1 * 4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH1)) = N3.frac (4591284301238048336767303599245234679091504174877225978572352361975301095463983290686848624066926923504496908421313099509850028) (4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4591284301238048336767303599245234679091504174877225978572352361975301095463983290686848624066926923504496908421313099509850028 : Int) * 4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865 = (4591284301238048336767303599245234679091504174877225978572352361975301095463983290686848624066926923504496908421313099509850028 : Int) * 4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082E2LogY ^ 2) * q11EdgeS000G012082E2LogH1)) = q11EdgeS000G012082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082E2LogY ^ 2) 0 5 q11EdgeS000G012082E2LogH1 q11EdgeS000G012082E2LogH0 q11EdgeS000G012082E2LogH1_exact hBridge32
theorem q11EdgeS000G012082E2LogP0_exact : (q11EdgeS000G012082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082E2LogP0 := by
  have hBridge1 : q11EdgeS000G012082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082E2LogP1_exact : (q11EdgeS000G012082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082E2LogP1 := by
  have hBridge1 : q11EdgeS000G012082E2LogP1 = N3.frac (126607447530638883626841) (6527221009808870384541529) := rfl
  have hBridge2 : q11EdgeS000G012082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082E2LogY = N3.frac (355819402971) (2554842658523) := rfl
  have hInt4 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (355819402971 : Int) * (355819402971 : Int) * (6527221009808870384541529 : Int) = (126607447530638883626841 : Int) * 2554842658523 * 2554842658523 := rfl
  have hBridge8 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) = N3.frac (126607447530638883626841) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E2LogY ^ 2) = (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) := pow_two q11EdgeS000G012082E2LogY
  have hBridge10 : (q11EdgeS000G012082E2LogY ^ 2) = N3.frac (126607447530638883626841) (6527221009808870384541529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (126607447530638883626841 : Int) * (6527221009808870384541529 : Int) = (126607447530638883626841 : Int) * 1 * 6527221009808870384541529 := rfl
  have hBridge15 : (q11EdgeS000G012082E2LogP0 * (q11EdgeS000G012082E2LogY ^ 2)) = N3.frac (126607447530638883626841) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126607447530638883626841 : Int) * 6527221009808870384541529 = (126607447530638883626841 : Int) * 6527221009808870384541529 := rfl
  have hBridge19 : (q11EdgeS000G012082E2LogP0 * (q11EdgeS000G012082E2LogY ^ 2)) = q11EdgeS000G012082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E2LogY ^ 2) 0 q11EdgeS000G012082E2LogP0 q11EdgeS000G012082E2LogP1 q11EdgeS000G012082E2LogP0_exact hBridge19
theorem q11EdgeS000G012082E2LogP2_exact : (q11EdgeS000G012082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082E2LogP2 := by
  have hBridge1 : q11EdgeS000G012082E2LogP2 = N3.frac (16029445770223477951426504186594105510135639281) (42604614110890329616729025142553882996647525657841) := rfl
  have hBridge2 : q11EdgeS000G012082E2LogP1 = N3.frac (126607447530638883626841) (6527221009808870384541529) := rfl
  have hBridge3 : q11EdgeS000G012082E2LogY = N3.frac (355819402971) (2554842658523) := rfl
  have hInt4 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (355819402971 : Int) * (355819402971 : Int) * (6527221009808870384541529 : Int) = (126607447530638883626841 : Int) * 2554842658523 * 2554842658523 := rfl
  have hBridge8 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) = N3.frac (126607447530638883626841) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E2LogY ^ 2) = (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) := pow_two q11EdgeS000G012082E2LogY
  have hBridge10 : (q11EdgeS000G012082E2LogY ^ 2) = N3.frac (126607447530638883626841) (6527221009808870384541529) := hBridge9.trans hBridge8
  have hInt11 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42604614110890329616729025142553882996647525657841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126607447530638883626841 : Int) * (126607447530638883626841 : Int) * (42604614110890329616729025142553882996647525657841 : Int) = (16029445770223477951426504186594105510135639281 : Int) * 6527221009808870384541529 * 6527221009808870384541529 := rfl
  have hBridge15 : (q11EdgeS000G012082E2LogP1 * (q11EdgeS000G012082E2LogY ^ 2)) = N3.frac (16029445770223477951426504186594105510135639281) (42604614110890329616729025142553882996647525657841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42604614110890329616729025142553882996647525657841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42604614110890329616729025142553882996647525657841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16029445770223477951426504186594105510135639281 : Int) * 42604614110890329616729025142553882996647525657841 = (16029445770223477951426504186594105510135639281 : Int) * 42604614110890329616729025142553882996647525657841 := rfl
  have hBridge19 : (q11EdgeS000G012082E2LogP1 * (q11EdgeS000G012082E2LogY ^ 2)) = q11EdgeS000G012082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E2LogY ^ 2) 1 q11EdgeS000G012082E2LogP1 q11EdgeS000G012082E2LogP2 q11EdgeS000G012082E2LogP1_exact hBridge19
theorem q11EdgeS000G012082E2LogP3_exact : (q11EdgeS000G012082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082E2LogP3 := by
  have hBridge1 : q11EdgeS000G012082E2LogP3 = N3.frac (2029447214298790371559274519772234904606166946191682105639697385541321) (278089732339402825768367924344393433708266472378337737278368240202908978889) := rfl
  have hBridge2 : q11EdgeS000G012082E2LogP2 = N3.frac (16029445770223477951426504186594105510135639281) (42604614110890329616729025142553882996647525657841) := rfl
  have hBridge3 : q11EdgeS000G012082E2LogY = N3.frac (355819402971) (2554842658523) := rfl
  have hInt4 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (355819402971 : Int) * (355819402971 : Int) * (6527221009808870384541529 : Int) = (126607447530638883626841 : Int) * 2554842658523 * 2554842658523 := rfl
  have hBridge8 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) = N3.frac (126607447530638883626841) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E2LogY ^ 2) = (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) := pow_two q11EdgeS000G012082E2LogY
  have hBridge10 : (q11EdgeS000G012082E2LogY ^ 2) = N3.frac (126607447530638883626841) (6527221009808870384541529) := hBridge9.trans hBridge8
  have hInt11 : (42604614110890329616729025142553882996647525657841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (278089732339402825768367924344393433708266472378337737278368240202908978889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16029445770223477951426504186594105510135639281 : Int) * (126607447530638883626841 : Int) * (278089732339402825768367924344393433708266472378337737278368240202908978889 : Int) = (2029447214298790371559274519772234904606166946191682105639697385541321 : Int) * 42604614110890329616729025142553882996647525657841 * 6527221009808870384541529 := rfl
  have hBridge15 : (q11EdgeS000G012082E2LogP2 * (q11EdgeS000G012082E2LogY ^ 2)) = N3.frac (2029447214298790371559274519772234904606166946191682105639697385541321) (278089732339402825768367924344393433708266472378337737278368240202908978889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (278089732339402825768367924344393433708266472378337737278368240202908978889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (278089732339402825768367924344393433708266472378337737278368240202908978889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2029447214298790371559274519772234904606166946191682105639697385541321 : Int) * 278089732339402825768367924344393433708266472378337737278368240202908978889 = (2029447214298790371559274519772234904606166946191682105639697385541321 : Int) * 278089732339402825768367924344393433708266472378337737278368240202908978889 := rfl
  have hBridge19 : (q11EdgeS000G012082E2LogP2 * (q11EdgeS000G012082E2LogY ^ 2)) = q11EdgeS000G012082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E2LogY ^ 2) 2 q11EdgeS000G012082E2LogP2 q11EdgeS000G012082E2LogP3 q11EdgeS000G012082E2LogP2_exact hBridge19
theorem q11EdgeS000G012082E2LogP4_exact : (q11EdgeS000G012082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082E2LogP4 := by
  have hBridge1 : q11EdgeS000G012082E2LogP4 = N3.frac (256943131700535348306413628394150137517362680955490727107535978981438588720447474634550196961) (1815153143537875391603681320096416702715496674151183352510482932045399599795966977420834419804781281) := rfl
  have hBridge2 : q11EdgeS000G012082E2LogP3 = N3.frac (2029447214298790371559274519772234904606166946191682105639697385541321) (278089732339402825768367924344393433708266472378337737278368240202908978889) := rfl
  have hBridge3 : q11EdgeS000G012082E2LogY = N3.frac (355819402971) (2554842658523) := rfl
  have hInt4 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (355819402971 : Int) * (355819402971 : Int) * (6527221009808870384541529 : Int) = (126607447530638883626841 : Int) * 2554842658523 * 2554842658523 := rfl
  have hBridge8 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) = N3.frac (126607447530638883626841) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E2LogY ^ 2) = (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) := pow_two q11EdgeS000G012082E2LogY
  have hBridge10 : (q11EdgeS000G012082E2LogY ^ 2) = N3.frac (126607447530638883626841) (6527221009808870384541529) := hBridge9.trans hBridge8
  have hInt11 : (278089732339402825768367924344393433708266472378337737278368240202908978889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1815153143537875391603681320096416702715496674151183352510482932045399599795966977420834419804781281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2029447214298790371559274519772234904606166946191682105639697385541321 : Int) * (126607447530638883626841 : Int) * (1815153143537875391603681320096416702715496674151183352510482932045399599795966977420834419804781281 : Int) = (256943131700535348306413628394150137517362680955490727107535978981438588720447474634550196961 : Int) * 278089732339402825768367924344393433708266472378337737278368240202908978889 * 6527221009808870384541529 := rfl
  have hBridge15 : (q11EdgeS000G012082E2LogP3 * (q11EdgeS000G012082E2LogY ^ 2)) = N3.frac (256943131700535348306413628394150137517362680955490727107535978981438588720447474634550196961) (1815153143537875391603681320096416702715496674151183352510482932045399599795966977420834419804781281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1815153143537875391603681320096416702715496674151183352510482932045399599795966977420834419804781281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1815153143537875391603681320096416702715496674151183352510482932045399599795966977420834419804781281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (256943131700535348306413628394150137517362680955490727107535978981438588720447474634550196961 : Int) * 1815153143537875391603681320096416702715496674151183352510482932045399599795966977420834419804781281 = (256943131700535348306413628394150137517362680955490727107535978981438588720447474634550196961 : Int) * 1815153143537875391603681320096416702715496674151183352510482932045399599795966977420834419804781281 := rfl
  have hBridge19 : (q11EdgeS000G012082E2LogP3 * (q11EdgeS000G012082E2LogY ^ 2)) = q11EdgeS000G012082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E2LogY ^ 2) 3 q11EdgeS000G012082E2LogP3 q11EdgeS000G012082E2LogP4 q11EdgeS000G012082E2LogP3_exact hBridge19
theorem q11EdgeS000G012082E2LogP5_exact : (q11EdgeS000G012082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082E2LogP5 := by
  have hBridge1 : q11EdgeS000G012082E2LogP5 = N3.frac (32530914065133565543487260562616606420561745151577394070886937201507075745015862513496252022941933737211114576230201) (11847905734521036464514897367491727215722862678329221298893687837638629472559085359919522389815713924056770211320945306318649) := rfl
  have hBridge2 : q11EdgeS000G012082E2LogP4 = N3.frac (256943131700535348306413628394150137517362680955490727107535978981438588720447474634550196961) (1815153143537875391603681320096416702715496674151183352510482932045399599795966977420834419804781281) := rfl
  have hBridge3 : q11EdgeS000G012082E2LogY = N3.frac (355819402971) (2554842658523) := rfl
  have hInt4 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (355819402971 : Int) * (355819402971 : Int) * (6527221009808870384541529 : Int) = (126607447530638883626841 : Int) * 2554842658523 * 2554842658523 := rfl
  have hBridge8 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) = N3.frac (126607447530638883626841) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E2LogY ^ 2) = (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) := pow_two q11EdgeS000G012082E2LogY
  have hBridge10 : (q11EdgeS000G012082E2LogY ^ 2) = N3.frac (126607447530638883626841) (6527221009808870384541529) := hBridge9.trans hBridge8
  have hInt11 : (1815153143537875391603681320096416702715496674151183352510482932045399599795966977420834419804781281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11847905734521036464514897367491727215722862678329221298893687837638629472559085359919522389815713924056770211320945306318649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (256943131700535348306413628394150137517362680955490727107535978981438588720447474634550196961 : Int) * (126607447530638883626841 : Int) * (11847905734521036464514897367491727215722862678329221298893687837638629472559085359919522389815713924056770211320945306318649 : Int) = (32530914065133565543487260562616606420561745151577394070886937201507075745015862513496252022941933737211114576230201 : Int) * 1815153143537875391603681320096416702715496674151183352510482932045399599795966977420834419804781281 * 6527221009808870384541529 := rfl
  have hBridge15 : (q11EdgeS000G012082E2LogP4 * (q11EdgeS000G012082E2LogY ^ 2)) = N3.frac (32530914065133565543487260562616606420561745151577394070886937201507075745015862513496252022941933737211114576230201) (11847905734521036464514897367491727215722862678329221298893687837638629472559085359919522389815713924056770211320945306318649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11847905734521036464514897367491727215722862678329221298893687837638629472559085359919522389815713924056770211320945306318649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11847905734521036464514897367491727215722862678329221298893687837638629472559085359919522389815713924056770211320945306318649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32530914065133565543487260562616606420561745151577394070886937201507075745015862513496252022941933737211114576230201 : Int) * 11847905734521036464514897367491727215722862678329221298893687837638629472559085359919522389815713924056770211320945306318649 = (32530914065133565543487260562616606420561745151577394070886937201507075745015862513496252022941933737211114576230201 : Int) * 11847905734521036464514897367491727215722862678329221298893687837638629472559085359919522389815713924056770211320945306318649 := rfl
  have hBridge19 : (q11EdgeS000G012082E2LogP4 * (q11EdgeS000G012082E2LogY ^ 2)) = q11EdgeS000G012082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E2LogY ^ 2) 4 q11EdgeS000G012082E2LogP4 q11EdgeS000G012082E2LogP5 q11EdgeS000G012082E2LogP4_exact hBridge19
theorem q11EdgeS000G012082E2LogP6_exact : (q11EdgeS000G012082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082E2LogP6 := by
  have hBridge1 : q11EdgeS000G012082E2LogP6 = N3.frac (4118655995625120370351264706162429407233056346094510751262971115118327865199780519598270481217975531674370323007658692589811481584198425041) (77333899232600705831130538456210405279119254761937932600351759525112704180429738710822227309463346783855874283239904149354499094228224433776647674321) := rfl
  have hBridge2 : q11EdgeS000G012082E2LogP5 = N3.frac (32530914065133565543487260562616606420561745151577394070886937201507075745015862513496252022941933737211114576230201) (11847905734521036464514897367491727215722862678329221298893687837638629472559085359919522389815713924056770211320945306318649) := rfl
  have hBridge3 : q11EdgeS000G012082E2LogY = N3.frac (355819402971) (2554842658523) := rfl
  have hInt4 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (355819402971 : Int) * (355819402971 : Int) * (6527221009808870384541529 : Int) = (126607447530638883626841 : Int) * 2554842658523 * 2554842658523 := rfl
  have hBridge8 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) = N3.frac (126607447530638883626841) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E2LogY ^ 2) = (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) := pow_two q11EdgeS000G012082E2LogY
  have hBridge10 : (q11EdgeS000G012082E2LogY ^ 2) = N3.frac (126607447530638883626841) (6527221009808870384541529) := hBridge9.trans hBridge8
  have hInt11 : (11847905734521036464514897367491727215722862678329221298893687837638629472559085359919522389815713924056770211320945306318649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77333899232600705831130538456210405279119254761937932600351759525112704180429738710822227309463346783855874283239904149354499094228224433776647674321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32530914065133565543487260562616606420561745151577394070886937201507075745015862513496252022941933737211114576230201 : Int) * (126607447530638883626841 : Int) * (77333899232600705831130538456210405279119254761937932600351759525112704180429738710822227309463346783855874283239904149354499094228224433776647674321 : Int) = (4118655995625120370351264706162429407233056346094510751262971115118327865199780519598270481217975531674370323007658692589811481584198425041 : Int) * 11847905734521036464514897367491727215722862678329221298893687837638629472559085359919522389815713924056770211320945306318649 * 6527221009808870384541529 := rfl
  have hBridge15 : (q11EdgeS000G012082E2LogP5 * (q11EdgeS000G012082E2LogY ^ 2)) = N3.frac (4118655995625120370351264706162429407233056346094510751262971115118327865199780519598270481217975531674370323007658692589811481584198425041) (77333899232600705831130538456210405279119254761937932600351759525112704180429738710822227309463346783855874283239904149354499094228224433776647674321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77333899232600705831130538456210405279119254761937932600351759525112704180429738710822227309463346783855874283239904149354499094228224433776647674321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77333899232600705831130538456210405279119254761937932600351759525112704180429738710822227309463346783855874283239904149354499094228224433776647674321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4118655995625120370351264706162429407233056346094510751262971115118327865199780519598270481217975531674370323007658692589811481584198425041 : Int) * 77333899232600705831130538456210405279119254761937932600351759525112704180429738710822227309463346783855874283239904149354499094228224433776647674321 = (4118655995625120370351264706162429407233056346094510751262971115118327865199780519598270481217975531674370323007658692589811481584198425041 : Int) * 77333899232600705831130538456210405279119254761937932600351759525112704180429738710822227309463346783855874283239904149354499094228224433776647674321 := rfl
  have hBridge19 : (q11EdgeS000G012082E2LogP5 * (q11EdgeS000G012082E2LogY ^ 2)) = q11EdgeS000G012082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E2LogY ^ 2) 5 q11EdgeS000G012082E2LogP5 q11EdgeS000G012082E2LogP6 q11EdgeS000G012082E2LogP5_exact hBridge19
def q11EdgeS000G012082E2LogPositive : QI := ⟨((-494525767267 : Rat) / 274877906944), ((-1978103069033 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082E2LogPositive_exact : logPos q11EdgeS000G012082E2LogArgument q11EdgeS000G012082E2LogK = q11EdgeS000G012082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082E2LogArgument q11EdgeS000G012082E2LogK q11EdgeS000G012082E2LogDown q11EdgeS000G012082E2LogUp q11EdgeS000G012082E2LogY q11EdgeS000G012082E2LogH0 q11EdgeS000G012082E2LogP6 q11EdgeS000G012082E2LogPositive
    q11EdgeS000G012082E2LogDown_exact q11EdgeS000G012082E2LogUp_exact q11EdgeS000G012082E2LogY_exact q11EdgeS000G012082E2LogH0_exact q11EdgeS000G012082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082E2LogDown = N3.frac (1455331030747) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082E2LogUp = N3.frac (363832757687) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G012082E2LogY = N3.frac (355819402971) (2554842658523) := rfl
  have hBridge7 : q11EdgeS000G012082E2LogH0 = N3.frac (4591284301238048336767303599245234679091504174877225978572352361975301095463983290686848624066926923504496908421313099509850028) (4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865) := rfl
  have hBridge8 : q11EdgeS000G012082E2LogP6 = N3.frac (4118655995625120370351264706162429407233056346094510751262971115118327865199780519598270481217975531674370323007658692589811481584198425041) (77333899232600705831130538456210405279119254761937932600351759525112704180429738710822227309463346783855874283239904149354499094228224433776647674321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1455331030747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1455331030746 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2554842658523 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2554842658522 rfl
  have hInt15 : (0 : Int) * 2554842658523 ≤ (355819402971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 355819402971 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G012082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11653770969114744414972206079631907513270206815963453310394248684034693712130473043096621143314202347184694522769224820925617083513472739395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355819402971 : Int) * (4591284301238048336767303599245234679091504174877225978572352361975301095463983290686848624066926923504496908421313099509850028 : Int) * (11653770969114744414972206079631907513270206815963453310394248684034693712130473043096621143314202347184694522769224820925617083513472739395 : Int) = (1633668038936647275337781514836938849731123792183168524920265656365093318035956810725714421936946759868055876988186889199456349696707633188 : Int) * 2554842658523 * 4561443707790599038838235486484314978053302131156750200074069817490872346935247863569016120079049860761856531358563942932679865 := rfl
  have hBridge21 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogH0) = N3.frac (1633668038936647275337781514836938849731123792183168524920265656365093318035956810725714421936946759868055876988186889199456349696707633188) (11653770969114744414972206079631907513270206815963453310394248684034693712130473043096621143314202347184694522769224820925617083513472739395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11653770969114744414972206079631907513270206815963453310394248684034693712130473043096621143314202347184694522769224820925617083513472739395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11653770969114744414972206079631907513270206815963453310394248684034693712130473043096621143314202347184694522769224820925617083513472739395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1633668038936647275337781514836938849731123792183168524920265656365093318035956810725714421936946759868055876988186889199456349696707633188 : Int) * (11653770969114744414972206079631907513270206815963453310394248684034693712130473043096621143314202347184694522769224820925617083513472739395 : Int) = (3267336077873294550675563029673877699462247584366337049840531312730186636071913621451428843873893519736111753976373778398912699393415266376 : Int) * 1 * 11653770969114744414972206079631907513270206815963453310394248684034693712130473043096621143314202347184694522769224820925617083513472739395 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogH0)) = N3.frac (3267336077873294550675563029673877699462247584366337049840531312730186636071913621451428843873893519736111753976373778398912699393415266376) (11653770969114744414972206079631907513270206815963453310394248684034693712130473043096621143314202347184694522769224820925617083513472739395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (77333899232600705831130538456210405279119254761937932600351759525112704180429738710822227309463346783855874283239904149354499094228224433776647674321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (197575944709367376836931813164117080043160310695948035196201079790099729129530769516567305930549550333691423710663103818736547320269032397291836901456968718887883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355819402971 : Int) * (4118655995625120370351264706162429407233056346094510751262971115118327865199780519598270481217975531674370323007658692589811481584198425041 : Int) * (197575944709367376836931813164117080043160310695948035196201079790099729129530769516567305930549550333691423710663103818736547320269032397291836901456968718887883 : Int) = (1465497717406259918108397417301499376232599538122951563054731066401021533015218872123692767391152922593660748314945541057845143174730444865687116196811 : Int) * 2554842658523 * 77333899232600705831130538456210405279119254761937932600351759525112704180429738710822227309463346783855874283239904149354499094228224433776647674321 := rfl
  have hBridge31 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogP6) = N3.frac (1465497717406259918108397417301499376232599538122951563054731066401021533015218872123692767391152922593660748314945541057845143174730444865687116196811) (197575944709367376836931813164117080043160310695948035196201079790099729129530769516567305930549550333691423710663103818736547320269032397291836901456968718887883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2554842658523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (355819402971 : Int) * (355819402971 : Int) * (6527221009808870384541529 : Int) = (126607447530638883626841 : Int) * 2554842658523 * 2554842658523 := rfl
  have hBridge36 : (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) = N3.frac (126607447530638883626841) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G012082E2LogY ^ 2) = (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogY) := pow_two q11EdgeS000G012082E2LogY
  have hBridge38 : (q11EdgeS000G012082E2LogY ^ 2) = N3.frac (126607447530638883626841) (6527221009808870384541529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6527221009808870384541529 - (126607447530638883626841 : Int) * 1) * (6527221009808870384541529 : Int) = (6400613562278231500914688 : Int) * 1 * 6527221009808870384541529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G012082E2LogY ^ 2)) = N3.frac (6400613562278231500914688) (6527221009808870384541529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (197575944709367376836931813164117080043160310695948035196201079790099729129530769516567305930549550333691423710663103818736547320269032397291836901456968718887883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6527221009808870384541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (193743596147013408895292653395435859461439436432844953563836514767906623471917722329840517919284064527487210316780045807005365032107331865099528063287665702731776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6400613562278231500914688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1465497717406259918108397417301499376232599538122951563054731066401021533015218872123692767391152922593660748314945541057845143174730444865687116196811 : Int) * 6527221009808870384541529 * (193743596147013408895292653395435859461439436432844953563836514767906623471917722329840517919284064527487210316780045807005365032107331865099528063287665702731776 : Int) = (1465497717406259918108397417301499376232599538122951563054731066401021533015218872123692767391152922593660748314945541057845143174730444865687116196811 : Int) * 197575944709367376836931813164117080043160310695948035196201079790099729129530769516567305930549550333691423710663103818736547320269032397291836901456968718887883 * (6400613562278231500914688 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogP6) / ((1 : Rat) - (q11EdgeS000G012082E2LogY ^ 2))) = N3.frac (1465497717406259918108397417301499376232599538122951563054731066401021533015218872123692767391152922593660748314945541057845143174730444865687116196811) (193743596147013408895292653395435859461439436432844953563836514767906623471917722329840517919284064527487210316780045807005365032107331865099528063287665702731776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (193743596147013408895292653395435859461439436432844953563836514767906623471917722329840517919284064527487210316780045807005365032107331865099528063287665702731776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (96871798073506704447646326697717929730719718216422476781918257383953311735958861164920258959642032263743605158390022903502682516053665932549764031643832851365888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1465497717406259918108397417301499376232599538122951563054731066401021533015218872123692767391152922593660748314945541057845143174730444865687116196811 : Int) * (96871798073506704447646326697717929730719718216422476781918257383953311735958861164920258959642032263743605158390022903502682516053665932549764031643832851365888 : Int) = (1465497717406259918108397417301499376232599538122951563054731066401021533015218872123692767391152922593660748314945541057845143174730444865687116196811 : Int) * 1 * 193743596147013408895292653395435859461439436432844953563836514767906623471917722329840517919284064527487210316780045807005365032107331865099528063287665702731776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogP6) / ((1 : Rat) - (q11EdgeS000G012082E2LogY ^ 2)))) = N3.frac (1465497717406259918108397417301499376232599538122951563054731066401021533015218872123692767391152922593660748314945541057845143174730444865687116196811) (96871798073506704447646326697717929730719718216422476781918257383953311735958861164920258959642032263743605158390022903502682516053665932549764031643832851365888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G012082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G012082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G012082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G012082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((363832757687 : Int) * 1099511627776 - (1455331030747 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G012082E2LogUp - q11EdgeS000G012082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1455331030747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1455331030747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1455331030747 : Int) = (1 : Int) * 1099511627776 * (1455331030747 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G012082E2LogUp - q11EdgeS000G012082E2LogDown) / q11EdgeS000G012082E2LogDown) = N3.frac (1) (1455331030747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11653770969114744414972206079631907513270206815963453310394248684034693712130473043096621143314202347184694522769224820925617083513472739395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (96871798073506704447646326697717929730719718216422476781918257383953311735958861164920258959642032263743605158390022903502682516053665932549764031643832851365888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3390512932572734655667621434420127540575190137574786687367139008438365910758560140772209063587471129231026180543650801622593888061878307639241741107534149797806080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3267336077873294550675563029673877699462247584366337049840531312730186636071913621451428843873893519736111753976373778398912699393415266376 : Int) * 96871798073506704447646326697717929730719718216422476781918257383953311735958861164920258959642032263743605158390022903502682516053665932549764031643832851365888 - (1465497717406259918108397417301499376232599538122951563054731066401021533015218872123692767391152922593660748314945541057845143174730444865687116196811 : Int) * 11653770969114744414972206079631907513270206815963453310394248684034693712130473043096621143314202347184694522769224820925617083513472739395) * (3390512932572734655667621434420127540575190137574786687367139008438365910758560140772209063587471129231026180543650801622593888061878307639241741107534149797806080 : Int) = (950588891428560899873240068543046363183832017064640210775138580878451581813031226397528301790190445464915797928793115938891692369214573843497701256130872168153919 : Int) * 11653770969114744414972206079631907513270206815963453310394248684034693712130473043096621143314202347184694522769224820925617083513472739395 * 96871798073506704447646326697717929730719718216422476781918257383953311735958861164920258959642032263743605158390022903502682516053665932549764031643832851365888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogP6) / ((1 : Rat) - (q11EdgeS000G012082E2LogY ^ 2))))) = N3.frac (950588891428560899873240068543046363183832017064640210775138580878451581813031226397528301790190445464915797928793115938891692369214573843497701256130872168153919) (3390512932572734655667621434420127540575190137574786687367139008438365910758560140772209063587471129231026180543650801622593888061878307639241741107534149797806080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G012082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3390512932572734655667621434420127540575190137574786687367139008438365910758560140772209063587471129231026180543650801622593888061878307639241741107534149797806080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (323344510323785272185098784868252519662398351438025158631051922649227706027847303464146524771449196742155664495816307222613705450237112773822950468781867008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((950588891428560899873240068543046363183832017064640210775138580878451581813031226397528301790190445464915797928793115938891692369214573843497701256130872168153919 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 3390512932572734655667621434420127540575190137574786687367139008438365910758560140772209063587471129231026180543650801622593888061878307639241741107534149797806080) * (323344510323785272185098784868252519662398351438025158631051922649227706027847303464146524771449196742155664495816307222613705450237112773822950468781867008000000000000000000000 : Int) = (-581720785919752889048110943590088517300382211852062288037354589800082843234497755008551302142016140833511350099319515363688400242470405847371408959269855062490885083691164284657 : Int) * 3390512932572734655667621434420127540575190137574786687367139008438365910758560140772209063587471129231026180543650801622593888061878307639241741107534149797806080 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogP6) / ((1 : Rat) - (q11EdgeS000G012082E2LogY ^ 2))))) + ((q11EdgeS000G012082E2LogK : Rat) * L2.hi)) = N3.frac (-581720785919752889048110943590088517300382211852062288037354589800082843234497755008551302142016140833511350099319515363688400242470405847371408959269855062490885083691164284657) (323344510323785272185098784868252519662398351438025158631051922649227706027847303464146524771449196742155664495816307222613705450237112773822950468781867008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11653770969114744414972206079631907513270206815963453310394248684034693712130473043096621143314202347184694522769224820925617083513472739395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (96871798073506704447646326697717929730719718216422476781918257383953311735958861164920258959642032263743605158390022903502682516053665932549764031643832851365888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (308228448415703150515238312220011594597744557961344244306103546221669628250778194615655369417042829930093289140331891056599444369261664330840158282503104527073280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3267336077873294550675563029673877699462247584366337049840531312730186636071913621451428843873893519736111753976373778398912699393415266376 : Int) * 96871798073506704447646326697717929730719718216422476781918257383953311735958861164920258959642032263743605158390022903502682516053665932549764031643832851365888 + (1465497717406259918108397417301499376232599538122951563054731066401021533015218872123692767391152922593660748314945541057845143174730444865687116196811 : Int) * 11653770969114744414972206079631907513270206815963453310394248684034693712130473043096621143314202347184694522769224820925617083513472739395) * (308228448415703150515238312220011594597744557961344244306103546221669628250778194615655369417042829930093289140331891056599444369261664330840158282503104527073280 : Int) = (86417171957376885462879842073694016581357906672811107131249562753843886951009339428053965712622630834754227500940851665539807294842157624157166581520815481993699 : Int) * 11653770969114744414972206079631907513270206815963453310394248684034693712130473043096621143314202347184694522769224820925617083513472739395 * 96871798073506704447646326697717929730719718216422476781918257383953311735958861164920258959642032263743605158390022903502682516053665932549764031643832851365888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogP6) / ((1 : Rat) - (q11EdgeS000G012082E2LogY ^ 2))))) = N3.frac (86417171957376885462879842073694016581357906672811107131249562753843886951009339428053965712622630834754227500940851665539807294842157624157166581520815481993699) (308228448415703150515238312220011594597744557961344244306103546221669628250778194615655369417042829930093289140331891056599444369261664330840158282503104527073280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (308228448415703150515238312220011594597744557961344244306103546221669628250778194615655369417042829930093289140331891056599444369261664330840158282503104527073280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1455331030747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3390512932572734655667621434420127540575190137574786687367139008438365910758560140772209063587471129231026180543650801622593888061878307639241741107534149797806080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((86417171957376885462879842073694016581357906672811107131249562753843886951009339428053965712622630834754227500940851665539807294842157624157166581520815481993699 : Int) * 1455331030747 + (1 : Int) * 308228448415703150515238312220011594597744557961344244306103546221669628250778194615655369417042829930093289140331891056599444369261664330840158282503104527073280) * (3390512932572734655667621434420127540575190137574786687367139008438365910758560140772209063587471129231026180543650801622593888061878307639241741107534149797806080 : Int) = (950588891533475459489492816565802963328103119238890107428680489676107803033992103160717653452032221748283952838017019841963935130182575201458136423077842718555329 : Int) * 308228448415703150515238312220011594597744557961344244306103546221669628250778194615655369417042829930093289140331891056599444369261664330840158282503104527073280 * 1455331030747 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogP6) / ((1 : Rat) - (q11EdgeS000G012082E2LogY ^ 2))))) + ((q11EdgeS000G012082E2LogUp - q11EdgeS000G012082E2LogDown) / q11EdgeS000G012082E2LogDown)) = N3.frac (950588891533475459489492816565802963328103119238890107428680489676107803033992103160717653452032221748283952838017019841963935130182575201458136423077842718555329) (3390512932572734655667621434420127540575190137574786687367139008438365910758560140772209063587471129231026180543650801622593888061878307639241741107534149797806080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G012082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3390512932572734655667621434420127540575190137574786687367139008438365910758560140772209063587471129231026180543650801622593888061878307639241741107534149797806080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (323344510323785272185098784868252519662398351438025158631051922649227706027847303464146524771449196742155664495816307222613705450237112773822950468781867008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((950588891533475459489492816565802963328103119238890107428680489676107803033992103160717653452032221748283952838017019841963935130182575201458136423077842718555329 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 3390512932572734655667621434420127540575190137574786687367139008438365910758560140772209063587471129231026180543650801622593888061878307639241741107534149797806080) * (323344510323785272185098784868252519662398351438025158631051922649227706027847303464146524771449196742155664495816307222613705450237112773822950468781867008000000000000000000000 : Int) = (-581720785909747456954831649879334618287695104148137128652124765809224709796095360352512593512968989582129973632569721615713497011555436044245243871461951250719574732956205402383 : Int) * 3390512932572734655667621434420127540575190137574786687367139008438365910758560140772209063587471129231026180543650801622593888061878307639241741107534149797806080 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogP6) / ((1 : Rat) - (q11EdgeS000G012082E2LogY ^ 2))))) + ((q11EdgeS000G012082E2LogUp - q11EdgeS000G012082E2LogDown) / q11EdgeS000G012082E2LogDown)) + ((q11EdgeS000G012082E2LogK : Rat) * L2.lo)) = N3.frac (-581720785909747456954831649879334618287695104148137128652124765809224709796095360352512593512968989582129973632569721615713497011555436044245243871461951250719574732956205402383) (323344510323785272185098784868252519662398351438025158631051922649227706027847303464146524771449196742155664495816307222613705450237112773822950468781867008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (323344510323785272185098784868252519662398351438025158631051922649227706027847303464146524771449196742155664495816307222613705450237112773822950468781867008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1978103069068 : Int) * 323344510323785272185098784868252519662398351438025158631051922649227706027847303464146524771449196742155664495816307222613705450237112773822950468781867008000000000000000000000 ≤ (-581720785919752889048110943590088517300382211852062288037354589800082843234497755008551302142016140833511350099319515363688400242470405847371408959269855062490885083691164284657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7736959394454160070248225344611316724931462586640353705613129249178968426289733877580807381741035900940555562072249865762505463718377902972027744867249011769966908147308167168 rfl
  have hInt114 : (-581720785919752889048110943590088517300382211852062288037354589800082843234497755008551302142016140833511350099319515363688400242470405847371408959269855062490885083691164284657 : Int) * 1099511627776 < ((-1978103069068 : Int)+1) * 323344510323785272185098784868252519662398351438025158631051922649227706027847303464146524771449196742155664495816307222613705450237112773822950468781867008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315607550929331112114850559523641202937466888851384804925438793400048737601557569586565717389708160841215108933744057356851199986518734870850922723914617996230033091852691832831 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogP6) / ((1 : Rat) - (q11EdgeS000G012082E2LogY ^ 2))))) + ((q11EdgeS000G012082E2LogK : Rat) * L2.hi))) = N3.frac (-1978103069068) 1099511627776 := root129_rdn_cert (-1978103069068 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (323344510323785272185098784868252519662398351438025158631051922649227706027847303464146524771449196742155664495816307222613705450237112773822950468781867008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1978103069033 : Int)-1) * 323344510323785272185098784868252519662398351438025158631051922649227706027847303464146524771449196742155664495816307222613705450237112773822950468781867008000000000000000000000 < (-581720785909747456954831649879334618287695104148137128652124765809224709796095360352512593512968989582129973632569721615713497011555436044245243871461951250719574732956205402383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15112535869502203483508359402346715515569373828072188300250599122269740636965568885209593414480954195173226652471559316296574236792572785162003485392324332842085505662600609791 rfl
  have hInt118 : (-581720785909747456954831649879334618287695104148137128652124765809224709796095360352512593512968989582129973632569721615713497011555436044245243871461951250719574732956205402383 : Int) * 1099511627776 ≤ (-1978103069033 : Int) * 323344510323785272185098784868252519662398351438025158631051922649227706027847303464146524771449196742155664495816307222613705450237112773822950468781867008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308231974454283068701590425465905804146828977609952970330801323526957965390881734578936931356968242546982437843344747906317131213444539988660946983389542675157914494337399390208 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogP6) / ((1 : Rat) - (q11EdgeS000G012082E2LogY ^ 2))))) + ((q11EdgeS000G012082E2LogUp - q11EdgeS000G012082E2LogDown) / q11EdgeS000G012082E2LogDown)) + ((q11EdgeS000G012082E2LogK : Rat) * L2.lo))) = N3.frac (-1978103069033) 1099511627776 := root129_rup_cert (-1978103069033 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G012082E2LogPositive.lo = N3.frac (-494525767267) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G012082E2LogPositive.hi = N3.frac (-1978103069033) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1978103069068 : Int) * 274877906944 = (-494525767267 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogP6) / ((1 : Rat) - (q11EdgeS000G012082E2LogY ^ 2))))) + ((q11EdgeS000G012082E2LogK : Rat) * L2.hi))) = q11EdgeS000G012082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1978103069033 : Int) * 1099511627776 = (-1978103069033 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082E2LogY * q11EdgeS000G012082E2LogP6) / ((1 : Rat) - (q11EdgeS000G012082E2LogY ^ 2))))) + ((q11EdgeS000G012082E2LogUp - q11EdgeS000G012082E2LogDown) / q11EdgeS000G012082E2LogDown)) + ((q11EdgeS000G012082E2LogK : Rat) * L2.lo))) = q11EdgeS000G012082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G012082E2LogValue : QI := ⟨((-494525767267 : Rat) / 274877906944), ((-1978103069033 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082E2LogValue_exact : logI q11EdgeS000G012082E2LogArgument = q11EdgeS000G012082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082E2LogArgument q11EdgeS000G012082E2LogK q11EdgeS000G012082E2LogPositive q11EdgeS000G012082E2LogValue q11EdgeS000G012082E2LogK_exact q11EdgeS000G012082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082E2LogArgument = N3.frac (258566253078421391749001014606988140863761) (1562787274117795418332975970135994025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562787274117795418332975970135994025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562787274117795418332975970135994024999999 rfl
  have hInt7 : (0 : Int) * 1562787274117795418332975970135994025000000 < (258566253078421391749001014606988140863761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258566253078421391749001014606988140863760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082E2LogPositive.lo = N3.frac (-494525767267) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G012082E2LogPositive.hi = N3.frac (-1978103069033) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G012082E2LogValue.lo = N3.frac (-494525767267) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G012082E2LogValue.hi = N3.frac (-1978103069033) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-494525767267 : Int) * 274877906944 = (-494525767267 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G012082E2LogPositive.lo = q11EdgeS000G012082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1978103069033 : Int) * 1099511627776 = (-1978103069033 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G012082E2LogPositive.hi = q11EdgeS000G012082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082E2AtanMagnitude : Rat := ((507752932632414200681 : Rat) / 27444716825000000000)
def q11EdgeS000G012082E2AtanReduced : Rat := ((27444716825000000000 : Rat) / 507752932632414200681)
def q11EdgeS000G012082E2AtanRatio : Rat := ((27444716825000000000 : Rat) / 507752932632414200681)
def q11EdgeS000G012082E2AtanDown : Rat := ((59430056097 : Rat) / 1099511627776)
def q11EdgeS000G012082E2AtanUp : Rat := ((29715028049 : Rat) / 549755813888)
def q11EdgeS000G012082E2AtanIndex : Nat := 0
theorem q11EdgeS000G012082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082E2AtanArgument = q11EdgeS000G012082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082E2AtanArgument = N3.frac (507752932632414200681) (27444716825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (0 : Int) * 27444716825000000000 ≤ (507752932632414200681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507752932632414200681 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082E2AtanMagnitude = N3.frac (507752932632414200681) (27444716825000000000) := rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (507752932632414200681 : Int) * 27444716825000000000 = (507752932632414200681 : Int) * 27444716825000000000 := rfl
  have hBridge11 : q11EdgeS000G012082E2AtanArgument = q11EdgeS000G012082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082E2AtanMagnitude = q11EdgeS000G012082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G012082E2AtanMagnitude = N3.frac (507752932632414200681) (27444716825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (1 : Int) * 27444716825000000000 < (507752932632414200681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480308215807414200680 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (507752932632414200681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (507752932632414200681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27444716825000000000 * (507752932632414200681 : Int) = (27444716825000000000 : Int) * 1 * (507752932632414200681 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082E2AtanMagnitude) = N3.frac (27444716825000000000) (507752932632414200681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082E2AtanReduced = N3.frac (27444716825000000000) (507752932632414200681) := rfl
  have hInt14 : (507752932632414200681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (507752932632414200681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27444716825000000000 : Int) * 507752932632414200681 = (27444716825000000000 : Int) * 507752932632414200681 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082E2AtanMagnitude) = q11EdgeS000G012082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082E2AtanIndex_exact : atIdx q11EdgeS000G012082E2AtanReduced = q11EdgeS000G012082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G012082E2AtanReduced = N3.frac (27444716825000000000) (507752932632414200681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (507752932632414200681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507752932632414200680 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27444716825000000000 : Int) * 8 < (1 : Int) * 507752932632414200681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288195198032414200680 rfl
  have hBridge13 : q11EdgeS000G012082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082E2AtanIndex]
theorem q11EdgeS000G012082E2AtanRatio_exact : (q11EdgeS000G012082E2AtanReduced - (q11EdgeS000G012082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082E2AtanReduced * ((q11EdgeS000G012082E2AtanIndex : Rat) / 4)) = q11EdgeS000G012082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G012082E2AtanReduced = N3.frac (27444716825000000000) (507752932632414200681) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (507752932632414200681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (507752932632414200681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27444716825000000000 : Int) * 1 - (0 : Int) * 507752932632414200681) * (507752932632414200681 : Int) = (27444716825000000000 : Int) * 507752932632414200681 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082E2AtanReduced - ((q11EdgeS000G012082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (27444716825000000000) (507752932632414200681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (507752932632414200681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27444716825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 507752932632414200681 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082E2AtanReduced * ((q11EdgeS000G012082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082E2AtanReduced * ((q11EdgeS000G012082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (507752932632414200681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (507752932632414200681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27444716825000000000 : Int) * 1 * (507752932632414200681 : Int) = (27444716825000000000 : Int) * 507752932632414200681 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082E2AtanReduced - ((q11EdgeS000G012082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082E2AtanReduced * ((q11EdgeS000G012082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27444716825000000000) (507752932632414200681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082E2AtanRatio = N3.frac (27444716825000000000) (507752932632414200681) := rfl
  have hInt35 : (507752932632414200681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (507752932632414200681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27444716825000000000 : Int) * 507752932632414200681 = (27444716825000000000 : Int) * 507752932632414200681 := rfl
  have hBridge38 : ((q11EdgeS000G012082E2AtanReduced - ((q11EdgeS000G012082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082E2AtanReduced * ((q11EdgeS000G012082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082E2AtanDown_exact : rdn q11EdgeS000G012082E2AtanRatio = q11EdgeS000G012082E2AtanDown := by
  have hBridge1 : q11EdgeS000G012082E2AtanRatio = N3.frac (27444716825000000000) (507752932632414200681) := rfl
  have hInt2 : 0 < (507752932632414200681 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59430056097 : Int) * 507752932632414200681 ≤ (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346486704188754397943 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 < ((59430056097 : Int)+1) * 507752932632414200681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161266228443659802737 rfl
  have hBridge5 : (rdn q11EdgeS000G012082E2AtanRatio) = N3.frac (59430056097) 1099511627776 := root129_rdn_cert (59430056097 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082E2AtanDown = N3.frac (59430056097) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59430056097 : Int) * 1099511627776 = (59430056097 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082E2AtanRatio) = q11EdgeS000G012082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082E2AtanUp_exact : rup q11EdgeS000G012082E2AtanRatio = q11EdgeS000G012082E2AtanUp := by
  have hBridge1 : q11EdgeS000G012082E2AtanRatio = N3.frac (27444716825000000000) (507752932632414200681) := rfl
  have hInt2 : 0 < (507752932632414200681 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59430056098 : Int)-1) * 507752932632414200681 < (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346486704188754397942 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 ≤ (59430056098 : Int) * 507752932632414200681 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161266228443659802738 rfl
  have hBridge5 : (rup q11EdgeS000G012082E2AtanRatio) = N3.frac (59430056098) 1099511627776 := root129_rup_cert (59430056098 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082E2AtanUp = N3.frac (29715028049) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59430056098 : Int) * 549755813888 = (29715028049 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082E2AtanRatio) = q11EdgeS000G012082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082E2AtanH0 : Rat := ((993199729451334266247077603229777097396687391792620914196915174889736436283014765801210847762196683353313452709793087834397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G012082E2AtanH1 : Rat := ((820916481762649833993671828518622166888452962383197345353134714461710089020916712684210510996700521 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G012082E2AtanH2 : Rat := ((135763961761424737598390494518136528463775226501957934535038811869028812957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G012082E2AtanH3 : Rat := ((16040074451154373595709885848324181398387931330951 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G012082E2AtanH4 : Rat := ((13266396631651687819907255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G012082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082E2AtanP1 : Rat := ((3531931567692566873409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G012082E2AtanP2 : Rat := ((12474540598863273094383128877949517831281281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G012082E2AtanP3 : Rat := ((44059223733587732138761914782716228387291932347446898158598356929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G012082E2AtanP4 : Rat := ((155614163152688068130832094343980716901569753389047655396988957433223981211122141000961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G012082E2AtanP5 : Rat := ((549618575219040443168347749609458408797306681910689172272739131791217780743403703860105355565336605434346049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G012082E2AtanP6 : Rat := ((1941215196006340498882917039129282430584261785414965830986178571346936448288241160862292648150034798147411966909151304578482311041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G012082E2AtanH6_exact : hsum (-q11EdgeS000G012082E2AtanDown ^ 2) 6 0 = q11EdgeS000G012082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G012082E2AtanDown = N3.frac (59430056097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59430056097 : Int) * (59430056097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3531931567692566873409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E2AtanDown ^ 2) = (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) := pow_two q11EdgeS000G012082E2AtanDown
  have hBridge8 : (q11EdgeS000G012082E2AtanDown ^ 2) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082E2AtanDown ^ 2)) = N3.frac (-3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082E2AtanH5_exact : hsum (-q11EdgeS000G012082E2AtanDown ^ 2) 5 1 = q11EdgeS000G012082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G012082E2AtanDown = N3.frac (59430056097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59430056097 : Int) * (59430056097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3531931567692566873409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E2AtanDown ^ 2) = (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) := pow_two q11EdgeS000G012082E2AtanDown
  have hBridge8 : (q11EdgeS000G012082E2AtanDown ^ 2) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082E2AtanDown ^ 2)) = N3.frac (-3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3531931567692566873409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH6)) = q11EdgeS000G012082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082E2AtanDown ^ 2) 5 0 q11EdgeS000G012082E2AtanH6 q11EdgeS000G012082E2AtanH5 q11EdgeS000G012082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8cff63249fac8db3 : q11EdgeS000G012082E2AtanH4 = N3.frac (13266396631651687819907255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E2AtanH4_exact : hsum (-q11EdgeS000G012082E2AtanDown ^ 2) 4 2 = q11EdgeS000G012082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G012082E2AtanDown = N3.frac (59430056097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59430056097 : Int) * (59430056097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3531931567692566873409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E2AtanDown ^ 2) = (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) := pow_two q11EdgeS000G012082E2AtanDown
  have hBridge8 : (q11EdgeS000G012082E2AtanDown ^ 2) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082E2AtanDown ^ 2)) = N3.frac (-3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082E2AtanH4 = N3.frac (13266396631651687819907255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8cff63249fac8db3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3531931567692566873409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3531931567692566873409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH5) = N3.frac (-3531931567692566873409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3531931567692566873409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13266396631651687819907255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH5)) = N3.frac (13266396631651687819907255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13266396631651687819907255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13266396631651687819907255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH5)) = q11EdgeS000G012082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082E2AtanDown ^ 2) 4 1 q11EdgeS000G012082E2AtanH5 q11EdgeS000G012082E2AtanH4 q11EdgeS000G012082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_87bd004f2051ba60 : q11EdgeS000G012082E2AtanH3 = N3.frac (16040074451154373595709885848324181398387931330951) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E2AtanH3_exact : hsum (-q11EdgeS000G012082E2AtanDown ^ 2) 3 3 = q11EdgeS000G012082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G012082E2AtanDown = N3.frac (59430056097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59430056097 : Int) * (59430056097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3531931567692566873409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E2AtanDown ^ 2) = (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) := pow_two q11EdgeS000G012082E2AtanDown
  have hBridge8 : (q11EdgeS000G012082E2AtanDown ^ 2) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082E2AtanDown ^ 2)) = N3.frac (-3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082E2AtanH3 = N3.frac (16040074451154373595709885848324181398387931330951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87bd004f2051ba60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082E2AtanH4 = N3.frac (13266396631651687819907255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8cff63249fac8db3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3531931567692566873409 : Int) * (13266396631651687819907255 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5206222783651214932949615936418831118189520255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH4) = N3.frac (-5206222783651214932949615936418831118189520255) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5206222783651214932949615936418831118189520255 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16040074451154373595709885848324181398387931330951 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH4)) = N3.frac (16040074451154373595709885848324181398387931330951) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16040074451154373595709885848324181398387931330951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16040074451154373595709885848324181398387931330951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH4)) = q11EdgeS000G012082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082E2AtanDown ^ 2) 3 2 q11EdgeS000G012082E2AtanH4 q11EdgeS000G012082E2AtanH3 q11EdgeS000G012082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_347018309258ae3f : q11EdgeS000G012082E2AtanH2 = N3.frac (135763961761424737598390494518136528463775226501957934535038811869028812957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E2AtanH2_exact : hsum (-q11EdgeS000G012082E2AtanDown ^ 2) 2 4 = q11EdgeS000G012082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G012082E2AtanDown = N3.frac (59430056097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59430056097 : Int) * (59430056097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3531931567692566873409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E2AtanDown ^ 2) = (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) := pow_two q11EdgeS000G012082E2AtanDown
  have hBridge8 : (q11EdgeS000G012082E2AtanDown ^ 2) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082E2AtanDown ^ 2)) = N3.frac (-3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082E2AtanH2 = N3.frac (135763961761424737598390494518136528463775226501957934535038811869028812957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_347018309258ae3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082E2AtanH3 = N3.frac (16040074451154373595709885848324181398387931330951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87bd004f2051ba60
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3531931567692566873409 : Int) * (16040074451154373595709885848324181398387931330951 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-56652445302171155904682607813639450988206711492945048064973126100581959 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH3) = N3.frac (-56652445302171155904682607813639450988206711492945048064973126100581959) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-56652445302171155904682607813639450988206711492945048064973126100581959 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135763961761424737598390494518136528463775226501957934535038811869028812957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH3)) = N3.frac (135763961761424737598390494518136528463775226501957934535038811869028812957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135763961761424737598390494518136528463775226501957934535038811869028812957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135763961761424737598390494518136528463775226501957934535038811869028812957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH3)) = q11EdgeS000G012082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082E2AtanDown ^ 2) 2 3 q11EdgeS000G012082E2AtanH3 q11EdgeS000G012082E2AtanH2 q11EdgeS000G012082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c5cf58d2b8353074 : q11EdgeS000G012082E2AtanH1 = N3.frac (820916481762649833993671828518622166888452962383197345353134714461710089020916712684210510996700521) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E2AtanH1_exact : hsum (-q11EdgeS000G012082E2AtanDown ^ 2) 1 5 = q11EdgeS000G012082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G012082E2AtanDown = N3.frac (59430056097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59430056097 : Int) * (59430056097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3531931567692566873409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E2AtanDown ^ 2) = (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) := pow_two q11EdgeS000G012082E2AtanDown
  have hBridge8 : (q11EdgeS000G012082E2AtanDown ^ 2) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082E2AtanDown ^ 2)) = N3.frac (-3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082E2AtanH1 = N3.frac (820916481762649833993671828518622166888452962383197345353134714461710089020916712684210510996700521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5cf58d2b8353074
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082E2AtanH2 = N3.frac (135763961761424737598390494518136528463775226501957934535038811869028812957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_347018309258ae3f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3531931567692566873409 : Int) * (135763961761424737598390494518136528463775226501957934535038811869028812957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-479509022300182576137176118885132411196092908037990358825434849948168468209966358209964157960413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH2) = N3.frac (-479509022300182576137176118885132411196092908037990358825434849948168468209966358209964157960413) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-479509022300182576137176118885132411196092908037990358825434849948168468209966358209964157960413 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820916481762649833993671828518622166888452962383197345353134714461710089020916712684210510996700521 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH2)) = N3.frac (820916481762649833993671828518622166888452962383197345353134714461710089020916712684210510996700521) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820916481762649833993671828518622166888452962383197345353134714461710089020916712684210510996700521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820916481762649833993671828518622166888452962383197345353134714461710089020916712684210510996700521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH2)) = q11EdgeS000G012082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082E2AtanDown ^ 2) 1 4 q11EdgeS000G012082E2AtanH2 q11EdgeS000G012082E2AtanH1 q11EdgeS000G012082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4592d957e0c6ea3d : q11EdgeS000G012082E2AtanH0 = N3.frac (993199729451334266247077603229777097396687391792620914196915174889736436283014765801210847762196683353313452709793087834397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E2AtanH0_exact : hsum (-q11EdgeS000G012082E2AtanDown ^ 2) 0 6 = q11EdgeS000G012082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G012082E2AtanDown = N3.frac (59430056097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59430056097 : Int) * (59430056097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3531931567692566873409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082E2AtanDown ^ 2) = (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) := pow_two q11EdgeS000G012082E2AtanDown
  have hBridge8 : (q11EdgeS000G012082E2AtanDown ^ 2) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082E2AtanDown ^ 2)) = N3.frac (-3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082E2AtanH0 = N3.frac (993199729451334266247077603229777097396687391792620914196915174889736436283014765801210847762196683353313452709793087834397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4592d957e0c6ea3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082E2AtanH1 = N3.frac (820916481762649833993671828518622166888452962383197345353134714461710089020916712684210510996700521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5cf58d2b8353074
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3531931567692566873409 : Int) * (820916481762649833993671828518622166888452962383197345353134714461710089020916712684210510996700521 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-966473612125540770451277991382474220249338446630138242888677378412898193469094131202613250656381749509268499714697115363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH1) = N3.frac (-966473612125540770451277991382474220249338446630138242888677378412898193469094131202613250656381749509268499714697115363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-966473612125540770451277991382474220249338446630138242888677378412898193469094131202613250656381749509268499714697115363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993199729451334266247077603229777097396687391792620914196915174889736436283014765801210847762196683353313452709793087834397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH1)) = N3.frac (993199729451334266247077603229777097396687391792620914196915174889736436283014765801210847762196683353313452709793087834397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993199729451334266247077603229777097396687391792620914196915174889736436283014765801210847762196683353313452709793087834397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993199729451334266247077603229777097396687391792620914196915174889736436283014765801210847762196683353313452709793087834397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082E2AtanDown ^ 2)) * q11EdgeS000G012082E2AtanH1)) = q11EdgeS000G012082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082E2AtanDown ^ 2) 0 5 q11EdgeS000G012082E2AtanH1 q11EdgeS000G012082E2AtanH0 q11EdgeS000G012082E2AtanH1_exact hBridge33
theorem q11EdgeS000G012082E2AtanP0_exact : (q11EdgeS000G012082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G012082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_03bfd5b157893dd1 : q11EdgeS000G012082E2AtanP1 = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E2AtanP1_exact : (q11EdgeS000G012082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G012082E2AtanP1 = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_03bfd5b157893dd1
  have hBridge2 : q11EdgeS000G012082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082E2AtanDown = N3.frac (59430056097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59430056097 : Int) * (59430056097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3531931567692566873409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E2AtanDown ^ 2) = (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) := pow_two q11EdgeS000G012082E2AtanDown
  have hBridge10 : (q11EdgeS000G012082E2AtanDown ^ 2) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3531931567692566873409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3531931567692566873409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082E2AtanP0 * (q11EdgeS000G012082E2AtanDown ^ 2)) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3531931567692566873409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3531931567692566873409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082E2AtanP0 * (q11EdgeS000G012082E2AtanDown ^ 2)) = q11EdgeS000G012082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E2AtanDown ^ 2) 0 q11EdgeS000G012082E2AtanP0 q11EdgeS000G012082E2AtanP1 q11EdgeS000G012082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4d719f33c46c67dc : q11EdgeS000G012082E2AtanP2 = N3.frac (12474540598863273094383128877949517831281281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E2AtanP2_exact : (q11EdgeS000G012082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G012082E2AtanP2 = N3.frac (12474540598863273094383128877949517831281281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d719f33c46c67dc
  have hBridge2 : q11EdgeS000G012082E2AtanP1 = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_03bfd5b157893dd1
  have hBridge3 : q11EdgeS000G012082E2AtanDown = N3.frac (59430056097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59430056097 : Int) * (59430056097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3531931567692566873409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E2AtanDown ^ 2) = (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) := pow_two q11EdgeS000G012082E2AtanDown
  have hBridge10 : (q11EdgeS000G012082E2AtanDown ^ 2) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3531931567692566873409 : Int) * (3531931567692566873409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12474540598863273094383128877949517831281281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082E2AtanP1 * (q11EdgeS000G012082E2AtanDown ^ 2)) = N3.frac (12474540598863273094383128877949517831281281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12474540598863273094383128877949517831281281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12474540598863273094383128877949517831281281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082E2AtanP1 * (q11EdgeS000G012082E2AtanDown ^ 2)) = q11EdgeS000G012082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E2AtanDown ^ 2) 1 q11EdgeS000G012082E2AtanP1 q11EdgeS000G012082E2AtanP2 q11EdgeS000G012082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3c62b2464813163b : q11EdgeS000G012082E2AtanP3 = N3.frac (44059223733587732138761914782716228387291932347446898158598356929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E2AtanP3_exact : (q11EdgeS000G012082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G012082E2AtanP3 = N3.frac (44059223733587732138761914782716228387291932347446898158598356929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c62b2464813163b
  have hBridge2 : q11EdgeS000G012082E2AtanP2 = N3.frac (12474540598863273094383128877949517831281281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d719f33c46c67dc
  have hBridge3 : q11EdgeS000G012082E2AtanDown = N3.frac (59430056097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59430056097 : Int) * (59430056097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3531931567692566873409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E2AtanDown ^ 2) = (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) := pow_two q11EdgeS000G012082E2AtanDown
  have hBridge10 : (q11EdgeS000G012082E2AtanDown ^ 2) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12474540598863273094383128877949517831281281 : Int) * (3531931567692566873409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (44059223733587732138761914782716228387291932347446898158598356929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082E2AtanP2 * (q11EdgeS000G012082E2AtanDown ^ 2)) = N3.frac (44059223733587732138761914782716228387291932347446898158598356929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44059223733587732138761914782716228387291932347446898158598356929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (44059223733587732138761914782716228387291932347446898158598356929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082E2AtanP2 * (q11EdgeS000G012082E2AtanDown ^ 2)) = q11EdgeS000G012082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E2AtanDown ^ 2) 2 q11EdgeS000G012082E2AtanP2 q11EdgeS000G012082E2AtanP3 q11EdgeS000G012082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a7e87f02bee3c692 : q11EdgeS000G012082E2AtanP4 = N3.frac (155614163152688068130832094343980716901569753389047655396988957433223981211122141000961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E2AtanP4_exact : (q11EdgeS000G012082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G012082E2AtanP4 = N3.frac (155614163152688068130832094343980716901569753389047655396988957433223981211122141000961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a7e87f02bee3c692
  have hBridge2 : q11EdgeS000G012082E2AtanP3 = N3.frac (44059223733587732138761914782716228387291932347446898158598356929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c62b2464813163b
  have hBridge3 : q11EdgeS000G012082E2AtanDown = N3.frac (59430056097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59430056097 : Int) * (59430056097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3531931567692566873409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E2AtanDown ^ 2) = (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) := pow_two q11EdgeS000G012082E2AtanDown
  have hBridge10 : (q11EdgeS000G012082E2AtanDown ^ 2) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44059223733587732138761914782716228387291932347446898158598356929 : Int) * (3531931567692566873409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (155614163152688068130832094343980716901569753389047655396988957433223981211122141000961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082E2AtanP3 * (q11EdgeS000G012082E2AtanDown ^ 2)) = N3.frac (155614163152688068130832094343980716901569753389047655396988957433223981211122141000961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155614163152688068130832094343980716901569753389047655396988957433223981211122141000961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (155614163152688068130832094343980716901569753389047655396988957433223981211122141000961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082E2AtanP3 * (q11EdgeS000G012082E2AtanDown ^ 2)) = q11EdgeS000G012082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E2AtanDown ^ 2) 3 q11EdgeS000G012082E2AtanP3 q11EdgeS000G012082E2AtanP4 q11EdgeS000G012082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cf0f97fe4b0ab02f : q11EdgeS000G012082E2AtanP5 = N3.frac (549618575219040443168347749609458408797306681910689172272739131791217780743403703860105355565336605434346049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E2AtanP5_exact : (q11EdgeS000G012082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G012082E2AtanP5 = N3.frac (549618575219040443168347749609458408797306681910689172272739131791217780743403703860105355565336605434346049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf0f97fe4b0ab02f
  have hBridge2 : q11EdgeS000G012082E2AtanP4 = N3.frac (155614163152688068130832094343980716901569753389047655396988957433223981211122141000961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a7e87f02bee3c692
  have hBridge3 : q11EdgeS000G012082E2AtanDown = N3.frac (59430056097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59430056097 : Int) * (59430056097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3531931567692566873409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E2AtanDown ^ 2) = (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) := pow_two q11EdgeS000G012082E2AtanDown
  have hBridge10 : (q11EdgeS000G012082E2AtanDown ^ 2) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155614163152688068130832094343980716901569753389047655396988957433223981211122141000961 : Int) * (3531931567692566873409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (549618575219040443168347749609458408797306681910689172272739131791217780743403703860105355565336605434346049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082E2AtanP4 * (q11EdgeS000G012082E2AtanDown ^ 2)) = N3.frac (549618575219040443168347749609458408797306681910689172272739131791217780743403703860105355565336605434346049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (549618575219040443168347749609458408797306681910689172272739131791217780743403703860105355565336605434346049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (549618575219040443168347749609458408797306681910689172272739131791217780743403703860105355565336605434346049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082E2AtanP4 * (q11EdgeS000G012082E2AtanDown ^ 2)) = q11EdgeS000G012082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E2AtanDown ^ 2) 4 q11EdgeS000G012082E2AtanP4 q11EdgeS000G012082E2AtanP5 q11EdgeS000G012082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cee3afabcae5bd03 : q11EdgeS000G012082E2AtanP6 = N3.frac (1941215196006340498882917039129282430584261785414965830986178571346936448288241160862292648150034798147411966909151304578482311041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E2AtanP6_exact : (q11EdgeS000G012082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G012082E2AtanP6 = N3.frac (1941215196006340498882917039129282430584261785414965830986178571346936448288241160862292648150034798147411966909151304578482311041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cee3afabcae5bd03
  have hBridge2 : q11EdgeS000G012082E2AtanP5 = N3.frac (549618575219040443168347749609458408797306681910689172272739131791217780743403703860105355565336605434346049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf0f97fe4b0ab02f
  have hBridge3 : q11EdgeS000G012082E2AtanDown = N3.frac (59430056097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59430056097 : Int) * (59430056097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3531931567692566873409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082E2AtanDown ^ 2) = (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanDown) := pow_two q11EdgeS000G012082E2AtanDown
  have hBridge10 : (q11EdgeS000G012082E2AtanDown ^ 2) = N3.frac (3531931567692566873409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (549618575219040443168347749609458408797306681910689172272739131791217780743403703860105355565336605434346049 : Int) * (3531931567692566873409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1941215196006340498882917039129282430584261785414965830986178571346936448288241160862292648150034798147411966909151304578482311041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082E2AtanP5 * (q11EdgeS000G012082E2AtanDown ^ 2)) = N3.frac (1941215196006340498882917039129282430584261785414965830986178571346936448288241160862292648150034798147411966909151304578482311041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1941215196006340498882917039129282430584261785414965830986178571346936448288241160862292648150034798147411966909151304578482311041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1941215196006340498882917039129282430584261785414965830986178571346936448288241160862292648150034798147411966909151304578482311041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082E2AtanP5 * (q11EdgeS000G012082E2AtanDown ^ 2)) = q11EdgeS000G012082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082E2AtanDown ^ 2) 5 q11EdgeS000G012082E2AtanP5 q11EdgeS000G012082E2AtanP6 q11EdgeS000G012082E2AtanP5_exact hBridge19
def q11EdgeS000G012082E2AtanSeries : QI := ⟨((927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447 : Rat) / (5005 * 2 ^ 520)), ((927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G012082E2AtanShifted : QI := ⟨((927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447 : Rat) / (5005 * 2 ^ 520)), ((927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G012082E2AtanPositive : QI := ⟨((497003592957456910326221431527120600276757148985129795477137519238980648579422524619296604108275463846663023267224333042873432030340809689157543562561627013510461239137749923 : Rat) / (95462799072265625 * 2 ^ 520)), ((497003592957754922876812974305036786318412964936583668305985318770203677216927473640212961407628708653735950607571907376818611191497546374903079864083031974312059454793888861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G012082E2AtanValue : QI := ⟨((1667736544707 : Rat) / 1099511627776), ((1667736544709 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b7b95a7c86ed6070 : q11EdgeS000G012082E2AtanSeries.lo = N3.frac (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21d22ed2af4c58a4 : q11EdgeS000G012082E2AtanSeries.hi = N3.frac (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E2AtanSeries_exact : atser q11EdgeS000G012082E2AtanRatio = q11EdgeS000G012082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082E2AtanRatio q11EdgeS000G012082E2AtanDown q11EdgeS000G012082E2AtanUp q11EdgeS000G012082E2AtanH0 q11EdgeS000G012082E2AtanP6 q11EdgeS000G012082E2AtanSeries
    q11EdgeS000G012082E2AtanDown_exact q11EdgeS000G012082E2AtanUp_exact q11EdgeS000G012082E2AtanH0_exact q11EdgeS000G012082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082E2AtanDown = N3.frac (59430056097) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082E2AtanUp = N3.frac (29715028049) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G012082E2AtanH0 = N3.frac (993199729451334266247077603229777097396687391792620914196915174889736436283014765801210847762196683353313452709793087834397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4592d957e0c6ea3d
  have hBridge7 : q11EdgeS000G012082E2AtanP6 = N3.frac (1941215196006340498882917039129282430584261785414965830986178571346936448288241160862292648150034798147411966909151304578482311041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cee3afabcae5bd03
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (59430056097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59430056097 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (59430056097 : Int) * (993199729451334266247077603229777097396687391792620914196915174889736436283014765801210847762196683353313452709793087834397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (59025915636818018474562155622257961279090964356208078321378092548047602197844433699845277833032275807634764565367759871261061956168509 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanH0) = N3.frac (59025915636818018474562155622257961279090964356208078321378092548047602197844433699845277833032275807634764565367759871261061956168509) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59430056097 : Int) * (1941215196006340498882917039129282430584261785414965830986178571346936448288241160862292648150034798147411966909151304578482311041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (115366527995005666216294725470450398884979186392544795758846813326807749970864111815510452971587251326402764868779969733759936684288832466977 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanP6) = N3.frac (115366527995005666216294725470450398884979186392544795758846813326807749970864111815510452971587251326402764868779969733759936684288832466977) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (115366527995005666216294725470450398884979186392544795758846813326807749970864111815510452971587251326402764868779969733759936684288832466977 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (115366527995005666216294725470450398884979186392544795758846813326807749970864111815510452971587251326402764868779969733759936684288832466977 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanP6) / (13 : Rat)) = N3.frac (115366527995005666216294725470450398884979186392544795758846813326807749970864111815510452971587251326402764868779969733759936684288832466977) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((59025915636818018474562155622257961279090964356208078321378092548047602197844433699845277833032275807634764565367759871261061956168509 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (115366527995005666216294725470450398884979186392544795758846813326807749970864111815510452971587251326402764868779969733759936684288832466977 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanH0) - ((q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanP6) / (13 : Rat))) = N3.frac (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((59025915636818018474562155622257961279090964356208078321378092548047602197844433699845277833032275807634764565367759871261061956168509 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (115366527995005666216294725470450398884979186392544795758846813326807749970864111815510452971587251326402764868779969733759936684288832466977 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (927653394716674375997976438446821302933992148040915047810591185127799296805555933560053264727519761777456063408943738776313110875524975043710191983931146936737 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanH0) + ((q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanP6) / (13 : Rat))) = N3.frac (927653394716674375997976438446821302933992148040915047810591185127799296805555933560053264727519761777456063408943738776313110875524975043710191983931146936737) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29715028049 : Int) * 1099511627776 - (59430056097 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G012082E2AtanUp - q11EdgeS000G012082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((927653394716674375997976438446821302933992148040915047810591185127799296805555933560053264727519761777456063408943738776313110875524975043710191983931146936737 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanH0) + ((q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G012082E2AtanUp - q11EdgeS000G012082E2AtanDown)) = N3.frac (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082E2AtanSeries.lo = N3.frac (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7b95a7c86ed6070
  have hBridge52 : q11EdgeS000G012082E2AtanSeries.hi = N3.frac (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21d22ed2af4c58a4
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanH0) - ((q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanP6) / (13 : Rat))) = q11EdgeS000G012082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanH0) + ((q11EdgeS000G012082E2AtanDown * q11EdgeS000G012082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G012082E2AtanUp - q11EdgeS000G012082E2AtanDown)) = q11EdgeS000G012082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9e377ba45d6b57d2 : q11EdgeS000G012082E2AtanShifted.lo = N3.frac (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dac383e124731f8f : q11EdgeS000G012082E2AtanShifted.hi = N3.frac (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E2AtanShifted_exact : atanS q11EdgeS000G012082E2AtanReduced = q11EdgeS000G012082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082E2AtanReduced q11EdgeS000G012082E2AtanRatio q11EdgeS000G012082E2AtanIndex q11EdgeS000G012082E2AtanSeries q11EdgeS000G012082E2AtanShifted
    q11EdgeS000G012082E2AtanIndex_exact q11EdgeS000G012082E2AtanRatio_exact q11EdgeS000G012082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082E2AtanSeries.lo = N3.frac (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7b95a7c86ed6070
  have hBridge5 : q11EdgeS000G012082E2AtanSeries.hi = N3.frac (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21d22ed2af4c58a4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082E2AtanSeries.lo) = N3.frac (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082E2AtanSeries.hi) = N3.frac (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082E2AtanShifted.lo = N3.frac (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e377ba45d6b57d2
  have hBridge17 : q11EdgeS000G012082E2AtanShifted.hi = N3.frac (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dac383e124731f8f
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082E2AtanSeries.lo) = q11EdgeS000G012082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082E2AtanSeries.hi) = q11EdgeS000G012082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d0488df289a7fb0a : q11EdgeS000G012082E2AtanPositive.lo = N3.frac (497003592957456910326221431527120600276757148985129795477137519238980648579422524619296604108275463846663023267224333042873432030340809689157543562561627013510461239137749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a34688ac85523f1 : q11EdgeS000G012082E2AtanPositive.hi = N3.frac (497003592957754922876812974305036786318412964936583668305985318770203677216927473640212961407628708653735950607571907376818611191497546374903079864083031974312059454793888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082E2AtanPositive_exact : atanP q11EdgeS000G012082E2AtanMagnitude = q11EdgeS000G012082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082E2AtanMagnitude q11EdgeS000G012082E2AtanReduced q11EdgeS000G012082E2AtanShifted q11EdgeS000G012082E2AtanPositive
    q11EdgeS000G012082E2AtanReduced_exact q11EdgeS000G012082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082E2AtanMagnitude = N3.frac (507752932632414200681) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (1 : Int) * 27444716825000000000 < (507752932632414200681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480308215807414200680 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082E2AtanShifted.lo = N3.frac (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e377ba45d6b57d2
  have hBridge24 : q11EdgeS000G012082E2AtanShifted.hi = N3.frac (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dac383e124731f8f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (927653394732298727492307979564886197069106945401186781514629365737849377388480919112846191656221893823288840724598672566575751023116692161985029851889129267617 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (497003592957456910326221431527120600276757148985129795477137519238980648579422524619296604108275463846663023267224333042873432030340809689157543562561627013510461239137749923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082E2AtanShifted.hi) = N3.frac (497003592957456910326221431527120600276757148985129795477137519238980648579422524619296604108275463846663023267224333042873432030340809689157543562561627013510461239137749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (927653394716674287165749882292458316387053535794107906376617662868306562493509671918085787162153663834407275286760217446184161914948280048558945081530147364447 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (497003592957754922876812974305036786318412964936583668305985318770203677216927473640212961407628708653735950607571907376818611191497546374903079864083031974312059454793888861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082E2AtanShifted.lo) = N3.frac (497003592957754922876812974305036786318412964936583668305985318770203677216927473640212961407628708653735950607571907376818611191497546374903079864083031974312059454793888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082E2AtanPositive.lo = N3.frac (497003592957456910326221431527120600276757148985129795477137519238980648579422524619296604108275463846663023267224333042873432030340809689157543562561627013510461239137749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0488df289a7fb0a
  have hBridge46 : q11EdgeS000G012082E2AtanPositive.hi = N3.frac (497003592957754922876812974305036786318412964936583668305985318770203677216927473640212961407628708653735950607571907376818611191497546374903079864083031974312059454793888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a34688ac85523f1
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (497003592957456910326221431527120600276757148985129795477137519238980648579422524619296604108275463846663023267224333042873432030340809689157543562561627013510461239137749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (497003592957456910326221431527120600276757148985129795477137519238980648579422524619296604108275463846663023267224333042873432030340809689157543562561627013510461239137749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082E2AtanShifted.hi) = q11EdgeS000G012082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (497003592957754922876812974305036786318412964936583668305985318770203677216927473640212961407628708653735950607571907376818611191497546374903079864083031974312059454793888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (497003592957754922876812974305036786318412964936583668305985318770203677216927473640212961407628708653735950607571907376818611191497546374903079864083031974312059454793888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082E2AtanShifted.lo) = q11EdgeS000G012082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082E2AtanValue_exact : atanI q11EdgeS000G012082E2AtanArgument = q11EdgeS000G012082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082E2AtanArgument q11EdgeS000G012082E2AtanMagnitude q11EdgeS000G012082E2AtanPositive q11EdgeS000G012082E2AtanValue
    q11EdgeS000G012082E2AtanMagnitude_exact q11EdgeS000G012082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082E2AtanArgument = N3.frac (507752932632414200681) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (0 : Int) * 27444716825000000000 ≤ (507752932632414200681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507752932632414200681 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082E2AtanPositive.lo = N3.frac (497003592957456910326221431527120600276757148985129795477137519238980648579422524619296604108275463846663023267224333042873432030340809689157543562561627013510461239137749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0488df289a7fb0a
  have hBridge10 : q11EdgeS000G012082E2AtanPositive.hi = N3.frac (497003592957754922876812974305036786318412964936583668305985318770203677216927473640212961407628708653735950607571907376818611191497546374903079864083031974312059454793888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a34688ac85523f1
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1667736544707 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (497003592957456910326221431527120600276757148985129795477137519238980648579422524619296604108275463846663023267224333042873432030340809689157543562561627013510461239137749923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 79280297655530551351688432377751887696428902992226687803789704913116079689047323825712978999564067053011530411006314994380672168495311941257788680354297848901416527748661248 rfl
  have hInt13 : (497003592957456910326221431527120600276757148985129795477137519238980648579422524619296604108275463846663023267224333042873432030340809689157543562561627013510461239137749923 : Int) * 1099511627776 < ((1667736544707 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 248386102194873249836631856274690787440456965816684097623487761033306913331060599118102357242258939077792226670162448113641975211747815903380396931342239751098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G012082E2AtanPositive.lo) = N3.frac (1667736544707) 1099511627776 := root129_rdn_cert (1667736544707 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1667736544709 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (497003592957754922876812974305036786318412964936583668305985318770203677216927473640212961407628708653735950607571907376818611191497546374903079864083031974312059454793888861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 79282162403711501609130723683945551680056942009057815507274192286423027912580886238203152609914478849143590859060503317755809200542179108518316826104488127319828135344603135 rfl
  have hInt17 : (497003592957754922876812974305036786318412964936583668305985318770203677216927473640212961407628708653735950607571907376818611191497546374903079864083031974312059454793888861 : Int) * 1099511627776 ≤ (1667736544709 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 248384237446692299579189564968497123456828926799852969920003273659999965107527036705612183631908527281660166222108259790266838179700948736119868785592049472680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G012082E2AtanPositive.hi) = N3.frac (1667736544709) 1099511627776 := root129_rup_cert (1667736544709 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082E2AtanValue.lo = N3.frac (1667736544707) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G012082E2AtanValue.hi = N3.frac (1667736544709) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1667736544707 : Int) * 1099511627776 = (1667736544707 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082E2AtanPositive.lo) = q11EdgeS000G012082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1667736544709 : Int) * 1099511627776 = (1667736544709 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082E2AtanPositive.hi) = q11EdgeS000G012082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082E2 : EV := ⟨⟨((-811688197541 : Rat) / 1099511627776), ((-202922049383 : Rat) / 274877906944)⟩, ⟨((-494525767267 : Rat) / 549755813888), ((-1978103069033 : Rat) / 2199023255552)⟩, ⟨((1667736544707 : Rat) / 1099511627776), ((1667736544709 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G012082E2AtU_exact : edge q11EdgeS000G012082E2U q11EdgeS000G012082Y = q11EdgeS000G012082E2 := by
  refine q11Edge082_exact q11EdgeS000G012082E2U q11EdgeS000G012082Y q11EdgeS000G012082E2LogArgument q11EdgeS000G012082E2AtanArgument q11EdgeS000G012082E2LogValue q11EdgeS000G012082E2AtanValue q11EdgeS000G012082E2
    q11EdgeS000G012082E2LogArgument_exact q11EdgeS000G012082E2AtanArgument_exact q11EdgeS000G012082E2LogValue_exact q11EdgeS000G012082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082E2U = N3.frac (507752932632414200681) (1250114904365912845000) := rfl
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
  have hInt18 : (0 : Int) * 1250114904365912845000 ≤ (507752932632414200681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507752932632414200681 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082E2LogValue.lo = N3.frac (-494525767267) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G012082E2LogValue.hi = N3.frac (-1978103069033) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-494525767267 : Int) * (549755813888 : Int) = (-494525767267 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E2LogValue.lo) = N3.frac (-494525767267) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1978103069033 : Int) * (2199023255552 : Int) = (-1978103069033 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E2LogValue.hi) = N3.frac (-1978103069033) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082E2AtanValue.lo = N3.frac (1667736544707) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G012082E2AtanValue.hi = N3.frac (1667736544709) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-494525767267 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1044281581155 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1044281581155) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4739709908297942763221024768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (507752932632414200681 : Int) * (-1044281581155 : Int) * (4739709908297942763221024768000 : Int) = (-3656807140175625502703656260459 : Int) * 1250114904365912845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E2LogValue.lo) - (1 : Rat))) = N3.frac (-3656807140175625502703656260459) (4739709908297942763221024768000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (1667736544707 : Int) * (4295362104395010629169053696 : Int) = (143032991275586148735234375 : Int) * 250022980873182569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082E2AtanValue.lo) = N3.frac (143032991275586148735234375) (4295362104395010629169053696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4739709908297942763221024768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137451587340640340133409718272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3656807140175625502703656260459 : Int) * 4295362104395010629169053696 + (143032991275586148735234375 : Int) * 4739709908297942763221024768000) * (137451587340640340133409718272000 : Int) = (-101470351344274382818878531553311 : Int) * 4739709908297942763221024768000 * 4295362104395010629169053696 := rfl
  have hBridge57 : ((q11EdgeS000G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082E2AtanValue.lo)) = N3.frac (-101470351344274382818878531553311) (137451587340640340133409718272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1978103069033 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4177126324585 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4177126324585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (549806349362561360533638873088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (507752932632414200681 : Int) * (-4177126324585 : Int) * (549806349362561360533638873088000 : Int) = (-424189628256818287785197226808477 : Int) * 1250114904365912845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E2LogValue.hi) - (1 : Rat))) = N3.frac (-424189628256818287785197226808477) (549806349362561360533638873088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (1667736544709 : Int) * (4295362104395010629169053696 : Int) = (143032991275757678215390625 : Int) * 250022980873182569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082E2AtanValue.hi) = N3.frac (143032991275757678215390625) (4295362104395010629169053696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (549806349362561360533638873088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (549806349362561360533638873088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-424189628256818287785197226808477 : Int) * 4295362104395010629169053696 + (143032991275757678215390625 : Int) * 549806349362561360533638873088000) * (549806349362561360533638873088000 : Int) = (-405881405373521304973627226808477 : Int) * 549806349362561360533638873088000 * 4295362104395010629169053696 := rfl
  have hBridge77 : ((q11EdgeS000G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082E2AtanValue.hi)) = N3.frac (-405881405373521304973627226808477) (549806349362561360533638873088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137451587340640340133409718272000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-811688197541 : Int) * 137451587340640340133409718272000 ≤ (-101470351344274382818878531553311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127934828877596087650737836785664 rfl
  have hInt80 : (-101470351344274382818878531553311 : Int) * 1099511627776 < ((-811688197541 : Int)+1) * 137451587340640340133409718272000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9516758463044252482671881486335 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082E2AtanValue.lo))) = N3.frac (-811688197541) 1099511627776 := root129_rdn_cert (-811688197541 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (549806349362561360533638873088000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-811688197532 : Int)-1) * 549806349362561360533638873088000 < (-405881405373521304973627226808477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45390923092903011118770026446847 rfl
  have hInt84 : (-405881405373521304973627226808477 : Int) * 1099511627776 ≤ (-811688197532 : Int) * 549806349362561360533638873088000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 504415426269658349414868846641152 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082E2AtanValue.hi))) = N3.frac (-811688197532) 1099511627776 := root129_rup_cert (-811688197532 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082E2.g.lo = N3.frac (-811688197541) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-811688197541 : Int) * 1099511627776 = (-811688197541 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082E2AtanValue.lo))) = q11EdgeS000G012082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082E2.g.hi = N3.frac (-202922049383) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-811688197532 : Int) * 274877906944 = (-202922049383 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082E2AtanValue.hi))) = q11EdgeS000G012082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082E2.l.lo = N3.frac (-494525767267) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-494525767267 : Int) * 549755813888 = (-494525767267 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E2LogValue.lo) = q11EdgeS000G012082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082E2.l.hi = N3.frac (-1978103069033) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1978103069033 : Int) * 2199023255552 = (-1978103069033 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082E2LogValue.hi) = q11EdgeS000G012082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082E2.a.lo = N3.frac (1667736544707) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1667736544707 : Int) * 1099511627776 = (1667736544707 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G012082E2AtanValue.lo = q11EdgeS000G012082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082E2.a.hi = N3.frac (1667736544709) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1667736544709 : Int) * 1099511627776 = (1667736544709 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G012082E2AtanValue.hi = q11EdgeS000G012082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082E2_exact : edge (q11EdgeS000G012082X - 2) q11EdgeS000G012082Y = q11EdgeS000G012082E2 := by
  rw [q11EdgeS000G012082E2U_exact]
  exact q11EdgeS000G012082E2AtU_exact

end Li2Lean.P0.Q11Data
end
