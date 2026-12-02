/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G034.Coordinates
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
def q11EdgeS002G034082P03U : Rat := ((138702379300955841759 : Rat) / 78730644606610111250)
def q11EdgeS002G034082P03LogArgument : Rat := ((19486479780115292636644623635868248214081 : Rat) / 6198514400172345799224117070737376562500)
def q11EdgeS002G034082P03AtanArgument : Rat := ((46234126433651947253 : Rat) / 5250711659375000000)
theorem q11EdgeS002G034082P03U_exact : q11EdgeS002G034082X - pinnedEdge 3 = q11EdgeS002G034082P03U := by
  have hBridge1 : q11EdgeS002G034082X = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78730644606610111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751636128720348645161 : Int) * 32 - (20 : Int) * 314922578426440445000) * (78730644606610111250 : Int) = (138702379300955841759 : Int) * 314922578426440445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G034082X - pinnedEdge 3) = N3.frac (138702379300955841759) (78730644606610111250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G034082P03U = N3.frac (138702379300955841759) (78730644606610111250) := rfl
  have hInt9 : (78730644606610111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78730644606610111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (138702379300955841759 : Int) * 78730644606610111250 = (138702379300955841759 : Int) * 78730644606610111250 := rfl
  have hBridge12 : (q11EdgeS002G034082X - pinnedEdge 3) = q11EdgeS002G034082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G034082P03LogArgument_exact : q11EdgeS002G034082P03U ^ 2 + q11EdgeS002G034082Y ^ 2 = q11EdgeS002G034082P03LogArgument := by
  have hBridge1 : q11EdgeS002G034082P03U = N3.frac (138702379300955841759) (78730644606610111250) := rfl
  have hInt2 : (78730644606610111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78730644606610111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6198514400172345799224117070737376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138702379300955841759 : Int) * (138702379300955841759 : Int) * (6198514400172345799224117070737376562500 : Int) = (19238350023746223542416108010868248214081 : Int) * 78730644606610111250 * 78730644606610111250 := rfl
  have hBridge6 : (q11EdgeS002G034082P03U * q11EdgeS002G034082P03U) = N3.frac (19238350023746223542416108010868248214081) (6198514400172345799224117070737376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P03U ^ 2) = (q11EdgeS002G034082P03U * q11EdgeS002G034082P03U) := pow_two q11EdgeS002G034082P03U
  have hBridge8 : (q11EdgeS002G034082P03U ^ 2) = N3.frac (19238350023746223542416108010868248214081) (6198514400172345799224117070737376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt10 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12601707982500000 : Int) * (12601707982500000 : Int) * (3967049216110301311503434925271921 : Int) = (158803044076204220306250000000000 : Int) * 62984515685288089 * 62984515685288089 := rfl
  have hBridge14 : (q11EdgeS002G034082Y * q11EdgeS002G034082Y) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G034082Y ^ 2) = (q11EdgeS002G034082Y * q11EdgeS002G034082Y) := pow_two q11EdgeS002G034082Y
  have hBridge16 : (q11EdgeS002G034082Y ^ 2) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := hBridge15.trans hBridge14
  have hInt17 : (6198514400172345799224117070737376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6198514400172345799224117070737376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19238350023746223542416108010868248214081 : Int) * 3967049216110301311503434925271921 + (158803044076204220306250000000000 : Int) * 6198514400172345799224117070737376562500) * (6198514400172345799224117070737376562500 : Int) = (19486479780115292636644623635868248214081 : Int) * 6198514400172345799224117070737376562500 * 3967049216110301311503434925271921 := rfl
  have hBridge21 : ((q11EdgeS002G034082P03U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = N3.frac (19486479780115292636644623635868248214081) (6198514400172345799224117070737376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G034082P03LogArgument = N3.frac (19486479780115292636644623635868248214081) (6198514400172345799224117070737376562500) := rfl
  have hInt23 : (6198514400172345799224117070737376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6198514400172345799224117070737376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19486479780115292636644623635868248214081 : Int) * 6198514400172345799224117070737376562500 = (19486479780115292636644623635868248214081 : Int) * 6198514400172345799224117070737376562500 := rfl
  have hBridge26 : ((q11EdgeS002G034082P03U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = q11EdgeS002G034082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G034082P03AtanArgument_exact : q11EdgeS002G034082P03U / q11EdgeS002G034082Y = q11EdgeS002G034082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G034082P03U = N3.frac (138702379300955841759) (78730644606610111250) := rfl
  have hBridge2 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt3 : (78730644606610111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5250711659375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12601707982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138702379300955841759 : Int) * 62984515685288089 * (5250711659375000000 : Int) = (46234126433651947253 : Int) * 78730644606610111250 * (12601707982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G034082P03U / q11EdgeS002G034082Y) = N3.frac (46234126433651947253) (5250711659375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G034082P03AtanArgument = N3.frac (46234126433651947253) (5250711659375000000) := rfl
  have hInt10 : (5250711659375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5250711659375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (46234126433651947253 : Int) * 5250711659375000000 = (46234126433651947253 : Int) * 5250711659375000000 := rfl
  have hBridge13 : (q11EdgeS002G034082P03U / q11EdgeS002G034082Y) = q11EdgeS002G034082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G034082P03LogK : Int := 2
def q11EdgeS002G034082P03LogDown : Rat := ((864142991345 : Rat) / 1099511627776)
def q11EdgeS002G034082P03LogUp : Rat := ((432071495673 : Rat) / 549755813888)
def q11EdgeS002G034082P03LogY : Rat := ((-235368636431 : Rat) / 1963654619121)
theorem q11EdgeS002G034082P03LogK_exact : logRed q11EdgeS002G034082P03LogArgument = q11EdgeS002G034082P03LogK := by
  have hBridge1 : q11EdgeS002G034082P03LogArgument = N3.frac (19486479780115292636644623635868248214081) (6198514400172345799224117070737376562500) := rfl
  have hInt2 : (6198514400172345799224117070737376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2517124899237386138214887592549505692821 : Int) * 19486479780115292636644623635868248214081 + (-7913170848106808724129067273227934006373 : Int) * 6198514400172345799224117070737376562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G034082P03LogArgument.num = (19486479780115292636644623635868248214081 : Int) ∧ q11EdgeS002G034082P03LogArgument.den = (6198514400172345799224117070737376562500 : Nat) := N3.canonical hInt2 (2517124899237386138214887592549505692821) (-7913170848106808724129067273227934006373) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19486479780115292636644623635868248214081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19486479780115292636644623635868248214081 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19486479780115292636644623635868248214081 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6198514400172345799224117070737376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6198514400172345799224117070737376562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6198514400172345799224117070737376562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6198514400172345799224117070737376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12397028800344691598448234141474753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19486479780115292636644623635868248214081 : Int) * 1 * (12397028800344691598448234141474753125000 : Int) = (19486479780115292636644623635868248214081 : Int) * 6198514400172345799224117070737376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G034082P03LogArgument / pow2z (1 : Int)) = N3.frac (19486479780115292636644623635868248214081) (12397028800344691598448234141474753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12397028800344691598448234141474753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12397028800344691598448234141474753124999 rfl
  have hInt41 : (4 : Int) * 12397028800344691598448234141474753125000 < (19486479780115292636644623635868248214081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8871324138967111516140934341705732142242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G034082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G034082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G034082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19486479780115292636644623635868248214081 : Int) - (Nat.log2 6198514400172345799224117070737376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G034082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G034082P03LogDown_exact : rdn (q11EdgeS002G034082P03LogArgument / pow2z q11EdgeS002G034082P03LogK) = q11EdgeS002G034082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G034082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P03LogArgument = N3.frac (19486479780115292636644623635868248214081) (6198514400172345799224117070737376562500) := rfl
  have hInt10 : (6198514400172345799224117070737376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19486479780115292636644623635868248214081 : Int) * 1 * (24794057600689383196896468282949506250000 : Int) = (19486479780115292636644623635868248214081 : Int) * 6198514400172345799224117070737376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P03LogArgument / pow2z q11EdgeS002G034082P03LogK) = N3.frac (19486479780115292636644623635868248214081) (24794057600689383196896468282949506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24794057600689383196896468282949506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (864142991345 : Int) * 24794057600689383196896468282949506250000 ≤ (19486479780115292636644623635868248214081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18718833918623818418478902472031827663856 rfl
  have hInt18 : (19486479780115292636644623635868248214081 : Int) * 1099511627776 < ((864142991345 : Int)+1) * 24794057600689383196896468282949506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6075223682065564778417565810917678586143 rfl
  have hBridge19 : (rdn (q11EdgeS002G034082P03LogArgument / pow2z q11EdgeS002G034082P03LogK)) = N3.frac (864142991345) 1099511627776 := root129_rdn_cert (864142991345 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P03LogDown = N3.frac (864142991345) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864142991345 : Int) * 1099511627776 = (864142991345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G034082P03LogArgument / pow2z q11EdgeS002G034082P03LogK)) = q11EdgeS002G034082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P03LogUp_exact : rup (q11EdgeS002G034082P03LogArgument / pow2z q11EdgeS002G034082P03LogK) = q11EdgeS002G034082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G034082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P03LogArgument = N3.frac (19486479780115292636644623635868248214081) (6198514400172345799224117070737376562500) := rfl
  have hInt10 : (6198514400172345799224117070737376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19486479780115292636644623635868248214081 : Int) * 1 * (24794057600689383196896468282949506250000 : Int) = (19486479780115292636644623635868248214081 : Int) * 6198514400172345799224117070737376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P03LogArgument / pow2z q11EdgeS002G034082P03LogK) = N3.frac (19486479780115292636644623635868248214081) (24794057600689383196896468282949506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24794057600689383196896468282949506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((864142991346 : Int)-1) * 24794057600689383196896468282949506250000 < (19486479780115292636644623635868248214081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18718833918623818418478902472031827663855 rfl
  have hInt18 : (19486479780115292636644623635868248214081 : Int) * 1099511627776 ≤ (864142991346 : Int) * 24794057600689383196896468282949506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6075223682065564778417565810917678586144 rfl
  have hBridge19 : (rup (q11EdgeS002G034082P03LogArgument / pow2z q11EdgeS002G034082P03LogK)) = N3.frac (864142991346) 1099511627776 := root129_rup_cert (864142991346 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P03LogUp = N3.frac (432071495673) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864142991346 : Int) * 549755813888 = (432071495673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G034082P03LogArgument / pow2z q11EdgeS002G034082P03LogK)) = q11EdgeS002G034082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P03LogY_exact : logCoordinate q11EdgeS002G034082P03LogDown = q11EdgeS002G034082P03LogY := by
  have hBridge1 : q11EdgeS002G034082P03LogDown = N3.frac (864142991345) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((864142991345 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-235368636431 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082P03LogDown - (1 : Rat)) = N3.frac (-235368636431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((864142991345 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1963654619121 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G034082P03LogDown + (1 : Rat)) = N3.frac (1963654619121) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-235368636431 : Int) * 1099511627776 * (1963654619121 : Int) = (-235368636431 : Int) * 1099511627776 * (1963654619121 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G034082P03LogDown - (1 : Rat)) / (q11EdgeS002G034082P03LogDown + (1 : Rat))) = N3.frac (-235368636431) (1963654619121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G034082P03LogDown = ((q11EdgeS002G034082P03LogDown - (1 : Rat)) / (q11EdgeS002G034082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G034082P03LogDown = N3.frac (-235368636431) (1963654619121) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G034082P03LogY = N3.frac (-235368636431) (1963654619121) := rfl
  have hInt23 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-235368636431 : Int) * 1963654619121 = (-235368636431 : Int) * 1963654619121 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G034082P03LogDown = q11EdgeS002G034082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G034082P03LogH0 : Rat := ((329765083089438196092441984398588661340015561806352679531569148781422989029829795252480196120520774731413016507218921152644492 : Rat) / 328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385)
def q11EdgeS002G034082P03LogH1 : Rat := ((28617157339299327497819901533370324586065254816933756993883411405870530432595918028965782822135102987 : Rat) / 85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985)
def q11EdgeS002G034082P03LogH2 : Rat := ((4460312700316631570883540127580479190921465186889443890167660863794407858272 : Rat) / 22072491110318989238525831745832554308975451633024158186821486394609163927585)
def q11EdgeS002G034082P03LogH3 : Rat := ((165400020127325458668117742612900705023729304470391 : Rat) / 1144856724074632211905141935704764766148296367405837)
def q11EdgeS002G034082P03LogH4 : Rat := ((4768213294476236634522100 : Rat) / 42415334095147635366939051)
def q11EdgeS002G034082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P03LogP1 : Rat := ((55398395015388260417761 : Rat) / 3855939463195239578812641)
def q11EdgeS002G034082P03LogP2 : Rat := ((3068982170280994858208776345874829946244253121 : Rat) / 14868269143826392362404440723438503456471381394881)
def q11EdgeS002G034082P03LogP3 : Rat := ((170016686564410111001768066850968927572196326574748218704704888082081 : Rat) / 57331145741088283736430731807357283919416757488374436848886977648335490721)
def q11EdgeS002G034082P03LogP4 : Rat := ((9418651561502645319487783596354982636980643602266654841215074358560168295369182519118240641 : Rat) / 221065427333260002573580562925586988093530806877239499065741982919490188955647038836911957253004161)
def q11EdgeS002G034082P03LogP5 : Rat := ((521778179716427001966439425194361580460576789742788700348981495223284107763046418500559590568542711095629988424801 : Rat) / 852414905202436817285533031994798124635147704438263495805972849349187814197774276958860652251002086347803084479922612399201)
def q11EdgeS002G034082P03LogP6 : Rat := ((28905673710340869553384267134284536524822402168762920428787900625839474429255324225529476742507859648021151047551964250094307830593290561 : Rat) / 3286860271985905254600748426815887731806516243079602845254412058568464954245564107046651609422755289352243333520827654228855732261389362439877099841)
theorem q11EdgeS002G034082P03LogH6_exact : hsum (q11EdgeS002G034082P03LogY ^ 2) 6 0 = q11EdgeS002G034082P03LogH6 := by
  have hBridge1 : q11EdgeS002G034082P03LogY = N3.frac (-235368636431) (1963654619121) := rfl
  have hInt2 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235368636431 : Int) * (-235368636431 : Int) * (3855939463195239578812641 : Int) = (55398395015388260417761 : Int) * 1963654619121 * 1963654619121 := rfl
  have hBridge6 : (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) = N3.frac (55398395015388260417761) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P03LogY ^ 2) = (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) := pow_two q11EdgeS002G034082P03LogY
  have hBridge8 : (q11EdgeS002G034082P03LogY ^ 2) = N3.frac (55398395015388260417761) (3855939463195239578812641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G034082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G034082P03LogH5_exact : hsum (q11EdgeS002G034082P03LogY ^ 2) 5 1 = q11EdgeS002G034082P03LogH5 := by
  have hBridge1 : q11EdgeS002G034082P03LogY = N3.frac (-235368636431) (1963654619121) := rfl
  have hInt2 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235368636431 : Int) * (-235368636431 : Int) * (3855939463195239578812641 : Int) = (55398395015388260417761 : Int) * 1963654619121 * 1963654619121 := rfl
  have hBridge6 : (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) = N3.frac (55398395015388260417761) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P03LogY ^ 2) = (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) := pow_two q11EdgeS002G034082P03LogY
  have hBridge8 : (q11EdgeS002G034082P03LogY ^ 2) = N3.frac (55398395015388260417761) (3855939463195239578812641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55398395015388260417761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3855939463195239578812641 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH6)) = q11EdgeS002G034082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P03LogY ^ 2) 5 0 q11EdgeS002G034082P03LogH6 q11EdgeS002G034082P03LogH5 q11EdgeS002G034082P03LogH6_exact hBridge32
theorem q11EdgeS002G034082P03LogH4_exact : hsum (q11EdgeS002G034082P03LogY ^ 2) 4 2 = q11EdgeS002G034082P03LogH4 := by
  have hBridge1 : q11EdgeS002G034082P03LogY = N3.frac (-235368636431) (1963654619121) := rfl
  have hInt2 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235368636431 : Int) * (-235368636431 : Int) * (3855939463195239578812641 : Int) = (55398395015388260417761 : Int) * 1963654619121 * 1963654619121 := rfl
  have hBridge6 : (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) = N3.frac (55398395015388260417761) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P03LogY ^ 2) = (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) := pow_two q11EdgeS002G034082P03LogY
  have hBridge8 : (q11EdgeS002G034082P03LogY ^ 2) = N3.frac (55398395015388260417761) (3855939463195239578812641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P03LogH4 = N3.frac (4768213294476236634522100) (42415334095147635366939051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42415334095147635366939051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55398395015388260417761 : Int) * (1 : Int) * (42415334095147635366939051 : Int) = (55398395015388260417761 : Int) * 3855939463195239578812641 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH5) = N3.frac (55398395015388260417761) (42415334095147635366939051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42415334095147635366939051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42415334095147635366939051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42415334095147635366939051 + (55398395015388260417761 : Int) * 9) * (42415334095147635366939051 : Int) = (4768213294476236634522100 : Int) * 9 * 42415334095147635366939051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH5)) = N3.frac (4768213294476236634522100) (42415334095147635366939051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42415334095147635366939051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42415334095147635366939051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4768213294476236634522100 : Int) * 42415334095147635366939051 = (4768213294476236634522100 : Int) * 42415334095147635366939051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH5)) = q11EdgeS002G034082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P03LogY ^ 2) 4 1 q11EdgeS002G034082P03LogH5 q11EdgeS002G034082P03LogH4 q11EdgeS002G034082P03LogH5_exact hBridge32
theorem q11EdgeS002G034082P03LogH3_exact : hsum (q11EdgeS002G034082P03LogY ^ 2) 3 3 = q11EdgeS002G034082P03LogH3 := by
  have hBridge1 : q11EdgeS002G034082P03LogY = N3.frac (-235368636431) (1963654619121) := rfl
  have hInt2 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235368636431 : Int) * (-235368636431 : Int) * (3855939463195239578812641 : Int) = (55398395015388260417761 : Int) * 1963654619121 * 1963654619121 := rfl
  have hBridge6 : (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) = N3.frac (55398395015388260417761) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P03LogY ^ 2) = (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) := pow_two q11EdgeS002G034082P03LogY
  have hBridge8 : (q11EdgeS002G034082P03LogY ^ 2) = N3.frac (55398395015388260417761) (3855939463195239578812641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P03LogH3 = N3.frac (165400020127325458668117742612900705023729304470391) (1144856724074632211905141935704764766148296367405837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P03LogH4 = N3.frac (4768213294476236634522100) (42415334095147635366939051) := rfl
  have hInt19 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42415334095147635366939051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163550960582090315986448847957823538021185195343691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55398395015388260417761 : Int) * (4768213294476236634522100 : Int) * (163550960582090315986448847957823538021185195343691 : Int) = (264151363605020383095556379296738143220587018100 : Int) * 3855939463195239578812641 * 42415334095147635366939051 := rfl
  have hBridge23 : ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH4) = N3.frac (264151363605020383095556379296738143220587018100) (163550960582090315986448847957823538021185195343691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163550960582090315986448847957823538021185195343691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1144856724074632211905141935704764766148296367405837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 163550960582090315986448847957823538021185195343691 + (264151363605020383095556379296738143220587018100 : Int) * 7) * (1144856724074632211905141935704764766148296367405837 : Int) = (165400020127325458668117742612900705023729304470391 : Int) * 7 * 163550960582090315986448847957823538021185195343691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH4)) = N3.frac (165400020127325458668117742612900705023729304470391) (1144856724074632211905141935704764766148296367405837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1144856724074632211905141935704764766148296367405837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1144856724074632211905141935704764766148296367405837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (165400020127325458668117742612900705023729304470391 : Int) * 1144856724074632211905141935704764766148296367405837 = (165400020127325458668117742612900705023729304470391 : Int) * 1144856724074632211905141935704764766148296367405837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH4)) = q11EdgeS002G034082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P03LogY ^ 2) 3 2 q11EdgeS002G034082P03LogH4 q11EdgeS002G034082P03LogH3 q11EdgeS002G034082P03LogH4_exact hBridge32
theorem q11EdgeS002G034082P03LogH2_exact : hsum (q11EdgeS002G034082P03LogY ^ 2) 2 4 = q11EdgeS002G034082P03LogH2 := by
  have hBridge1 : q11EdgeS002G034082P03LogY = N3.frac (-235368636431) (1963654619121) := rfl
  have hInt2 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235368636431 : Int) * (-235368636431 : Int) * (3855939463195239578812641 : Int) = (55398395015388260417761 : Int) * 1963654619121 * 1963654619121 := rfl
  have hBridge6 : (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) = N3.frac (55398395015388260417761) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P03LogY ^ 2) = (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) := pow_two q11EdgeS002G034082P03LogY
  have hBridge8 : (q11EdgeS002G034082P03LogY ^ 2) = N3.frac (55398395015388260417761) (3855939463195239578812641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P03LogH2 = N3.frac (4460312700316631570883540127580479190921465186889443890167660863794407858272) (22072491110318989238525831745832554308975451633024158186821486394609163927585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P03LogH3 = N3.frac (165400020127325458668117742612900705023729304470391) (1144856724074632211905141935704764766148296367405837) := rfl
  have hInt19 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1144856724074632211905141935704764766148296367405837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4414498222063797847705166349166510861795090326604831637364297278921832785517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55398395015388260417761 : Int) * (165400020127325458668117742612900705023729304470391 : Int) * (4414498222063797847705166349166510861795090326604831637364297278921832785517 : Int) = (9162895650566744635674755682793665825274972056922450560672716974515014551 : Int) * 3855939463195239578812641 * 1144856724074632211905141935704764766148296367405837 := rfl
  have hBridge23 : ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH3) = N3.frac (9162895650566744635674755682793665825274972056922450560672716974515014551) (4414498222063797847705166349166510861795090326604831637364297278921832785517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4414498222063797847705166349166510861795090326604831637364297278921832785517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22072491110318989238525831745832554308975451633024158186821486394609163927585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4414498222063797847705166349166510861795090326604831637364297278921832785517 + (9162895650566744635674755682793665825274972056922450560672716974515014551 : Int) * 5) * (22072491110318989238525831745832554308975451633024158186821486394609163927585 : Int) = (4460312700316631570883540127580479190921465186889443890167660863794407858272 : Int) * 5 * 4414498222063797847705166349166510861795090326604831637364297278921832785517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH3)) = N3.frac (4460312700316631570883540127580479190921465186889443890167660863794407858272) (22072491110318989238525831745832554308975451633024158186821486394609163927585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22072491110318989238525831745832554308975451633024158186821486394609163927585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22072491110318989238525831745832554308975451633024158186821486394609163927585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4460312700316631570883540127580479190921465186889443890167660863794407858272 : Int) * 22072491110318989238525831745832554308975451633024158186821486394609163927585 = (4460312700316631570883540127580479190921465186889443890167660863794407858272 : Int) * 22072491110318989238525831745832554308975451633024158186821486394609163927585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH3)) = q11EdgeS002G034082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P03LogY ^ 2) 2 3 q11EdgeS002G034082P03LogH3 q11EdgeS002G034082P03LogH2 q11EdgeS002G034082P03LogH3_exact hBridge32
theorem q11EdgeS002G034082P03LogH1_exact : hsum (q11EdgeS002G034082P03LogY ^ 2) 1 5 = q11EdgeS002G034082P03LogH1 := by
  have hBridge1 : q11EdgeS002G034082P03LogY = N3.frac (-235368636431) (1963654619121) := rfl
  have hInt2 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235368636431 : Int) * (-235368636431 : Int) * (3855939463195239578812641 : Int) = (55398395015388260417761 : Int) * 1963654619121 * 1963654619121 := rfl
  have hBridge6 : (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) = N3.frac (55398395015388260417761) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P03LogY ^ 2) = (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) := pow_two q11EdgeS002G034082P03LogY
  have hBridge8 : (q11EdgeS002G034082P03LogY ^ 2) = N3.frac (55398395015388260417761) (3855939463195239578812641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P03LogH1 = N3.frac (28617157339299327497819901533370324586065254816933756993883411405870530432595918028965782822135102987) (85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P03LogH2 = N3.frac (4460312700316631570883540127580479190921465186889443890167660863794407858272) (22072491110318989238525831745832554308975451633024158186821486394609163927585) := rfl
  have hInt19 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22072491110318989238525831745832554308975451633024158186821486394609163927585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55398395015388260417761 : Int) * (4460312700316631570883540127580479190921465186889443890167660863794407858272 : Int) * (85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985 : Int) = (247094164864293834210395957919994447395467934354687947113190264535956183287881378228748307999568992 : Int) * 3855939463195239578812641 * 22072491110318989238525831745832554308975451633024158186821486394609163927585 := rfl
  have hBridge23 : ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH2) = N3.frac (247094164864293834210395957919994447395467934354687947113190264535956183287881378228748307999568992) (85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985 + (247094164864293834210395957919994447395467934354687947113190264535956183287881378228748307999568992 : Int) * 3) * (85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985 : Int) = (28617157339299327497819901533370324586065254816933756993883411405870530432595918028965782822135102987 : Int) * 3 * 85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH2)) = N3.frac (28617157339299327497819901533370324586065254816933756993883411405870530432595918028965782822135102987) (85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28617157339299327497819901533370324586065254816933756993883411405870530432595918028965782822135102987 : Int) * 85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985 = (28617157339299327497819901533370324586065254816933756993883411405870530432595918028965782822135102987 : Int) * 85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH2)) = q11EdgeS002G034082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P03LogY ^ 2) 1 4 q11EdgeS002G034082P03LogH2 q11EdgeS002G034082P03LogH1 q11EdgeS002G034082P03LogH2_exact hBridge32
theorem q11EdgeS002G034082P03LogH0_exact : hsum (q11EdgeS002G034082P03LogY ^ 2) 0 6 = q11EdgeS002G034082P03LogH0 := by
  have hBridge1 : q11EdgeS002G034082P03LogY = N3.frac (-235368636431) (1963654619121) := rfl
  have hInt2 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235368636431 : Int) * (-235368636431 : Int) * (3855939463195239578812641 : Int) = (55398395015388260417761 : Int) * 1963654619121 * 1963654619121 := rfl
  have hBridge6 : (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) = N3.frac (55398395015388260417761) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P03LogY ^ 2) = (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) := pow_two q11EdgeS002G034082P03LogY
  have hBridge8 : (q11EdgeS002G034082P03LogY ^ 2) = N3.frac (55398395015388260417761) (3855939463195239578812641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P03LogH0 = N3.frac (329765083089438196092441984398588661340015561806352679531569148781422989029829795252480196120520774731413016507218921152644492) (328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P03LogH1 = N3.frac (28617157339299327497819901533370324586065254816933756993883411405870530432595918028965782822135102987) (85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985) := rfl
  have hInt19 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55398395015388260417761 : Int) * (28617157339299327497819901533370324586065254816933756993883411405870530432595918028965782822135102987 : Int) * (328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385 : Int) = (1585344586500021437511767080591383355483695597621233646269601781985680563686698623318845003884971487508828982448715378952107 : Int) * 3855939463195239578812641 * 85110189523305100990828516726350990416009360647737207140310663424003722747924109952211103542406601985 := rfl
  have hBridge23 : ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH1) = N3.frac (1585344586500021437511767080591383355483695597621233646269601781985680563686698623318845003884971487508828982448715378952107) (328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385 + (1585344586500021437511767080591383355483695597621233646269601781985680563686698623318845003884971487508828982448715378952107 : Int) * 1) * (328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385 : Int) = (329765083089438196092441984398588661340015561806352679531569148781422989029829795252480196120520774731413016507218921152644492 : Int) * 1 * 328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH1)) = N3.frac (329765083089438196092441984398588661340015561806352679531569148781422989029829795252480196120520774731413016507218921152644492) (328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (329765083089438196092441984398588661340015561806352679531569148781422989029829795252480196120520774731413016507218921152644492 : Int) * 328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385 = (329765083089438196092441984398588661340015561806352679531569148781422989029829795252480196120520774731413016507218921152644492 : Int) * 328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P03LogY ^ 2) * q11EdgeS002G034082P03LogH1)) = q11EdgeS002G034082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P03LogY ^ 2) 0 5 q11EdgeS002G034082P03LogH1 q11EdgeS002G034082P03LogH0 q11EdgeS002G034082P03LogH1_exact hBridge32
theorem q11EdgeS002G034082P03LogP0_exact : (q11EdgeS002G034082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P03LogP0 := by
  have hBridge1 : q11EdgeS002G034082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G034082P03LogP1_exact : (q11EdgeS002G034082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P03LogP1 := by
  have hBridge1 : q11EdgeS002G034082P03LogP1 = N3.frac (55398395015388260417761) (3855939463195239578812641) := rfl
  have hBridge2 : q11EdgeS002G034082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P03LogY = N3.frac (-235368636431) (1963654619121) := rfl
  have hInt4 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235368636431 : Int) * (-235368636431 : Int) * (3855939463195239578812641 : Int) = (55398395015388260417761 : Int) * 1963654619121 * 1963654619121 := rfl
  have hBridge8 : (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) = N3.frac (55398395015388260417761) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P03LogY ^ 2) = (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) := pow_two q11EdgeS002G034082P03LogY
  have hBridge10 : (q11EdgeS002G034082P03LogY ^ 2) = N3.frac (55398395015388260417761) (3855939463195239578812641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (55398395015388260417761 : Int) * (3855939463195239578812641 : Int) = (55398395015388260417761 : Int) * 1 * 3855939463195239578812641 := rfl
  have hBridge15 : (q11EdgeS002G034082P03LogP0 * (q11EdgeS002G034082P03LogY ^ 2)) = N3.frac (55398395015388260417761) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55398395015388260417761 : Int) * 3855939463195239578812641 = (55398395015388260417761 : Int) * 3855939463195239578812641 := rfl
  have hBridge19 : (q11EdgeS002G034082P03LogP0 * (q11EdgeS002G034082P03LogY ^ 2)) = q11EdgeS002G034082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P03LogY ^ 2) 0 q11EdgeS002G034082P03LogP0 q11EdgeS002G034082P03LogP1 q11EdgeS002G034082P03LogP0_exact hBridge19
theorem q11EdgeS002G034082P03LogP2_exact : (q11EdgeS002G034082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P03LogP2 := by
  have hBridge1 : q11EdgeS002G034082P03LogP2 = N3.frac (3068982170280994858208776345874829946244253121) (14868269143826392362404440723438503456471381394881) := rfl
  have hBridge2 : q11EdgeS002G034082P03LogP1 = N3.frac (55398395015388260417761) (3855939463195239578812641) := rfl
  have hBridge3 : q11EdgeS002G034082P03LogY = N3.frac (-235368636431) (1963654619121) := rfl
  have hInt4 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235368636431 : Int) * (-235368636431 : Int) * (3855939463195239578812641 : Int) = (55398395015388260417761 : Int) * 1963654619121 * 1963654619121 := rfl
  have hBridge8 : (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) = N3.frac (55398395015388260417761) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P03LogY ^ 2) = (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) := pow_two q11EdgeS002G034082P03LogY
  have hBridge10 : (q11EdgeS002G034082P03LogY ^ 2) = N3.frac (55398395015388260417761) (3855939463195239578812641) := hBridge9.trans hBridge8
  have hInt11 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14868269143826392362404440723438503456471381394881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55398395015388260417761 : Int) * (55398395015388260417761 : Int) * (14868269143826392362404440723438503456471381394881 : Int) = (3068982170280994858208776345874829946244253121 : Int) * 3855939463195239578812641 * 3855939463195239578812641 := rfl
  have hBridge15 : (q11EdgeS002G034082P03LogP1 * (q11EdgeS002G034082P03LogY ^ 2)) = N3.frac (3068982170280994858208776345874829946244253121) (14868269143826392362404440723438503456471381394881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14868269143826392362404440723438503456471381394881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14868269143826392362404440723438503456471381394881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3068982170280994858208776345874829946244253121 : Int) * 14868269143826392362404440723438503456471381394881 = (3068982170280994858208776345874829946244253121 : Int) * 14868269143826392362404440723438503456471381394881 := rfl
  have hBridge19 : (q11EdgeS002G034082P03LogP1 * (q11EdgeS002G034082P03LogY ^ 2)) = q11EdgeS002G034082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P03LogY ^ 2) 1 q11EdgeS002G034082P03LogP1 q11EdgeS002G034082P03LogP2 q11EdgeS002G034082P03LogP1_exact hBridge19
theorem q11EdgeS002G034082P03LogP3_exact : (q11EdgeS002G034082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P03LogP3 := by
  have hBridge1 : q11EdgeS002G034082P03LogP3 = N3.frac (170016686564410111001768066850968927572196326574748218704704888082081) (57331145741088283736430731807357283919416757488374436848886977648335490721) := rfl
  have hBridge2 : q11EdgeS002G034082P03LogP2 = N3.frac (3068982170280994858208776345874829946244253121) (14868269143826392362404440723438503456471381394881) := rfl
  have hBridge3 : q11EdgeS002G034082P03LogY = N3.frac (-235368636431) (1963654619121) := rfl
  have hInt4 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235368636431 : Int) * (-235368636431 : Int) * (3855939463195239578812641 : Int) = (55398395015388260417761 : Int) * 1963654619121 * 1963654619121 := rfl
  have hBridge8 : (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) = N3.frac (55398395015388260417761) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P03LogY ^ 2) = (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) := pow_two q11EdgeS002G034082P03LogY
  have hBridge10 : (q11EdgeS002G034082P03LogY ^ 2) = N3.frac (55398395015388260417761) (3855939463195239578812641) := hBridge9.trans hBridge8
  have hInt11 : (14868269143826392362404440723438503456471381394881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57331145741088283736430731807357283919416757488374436848886977648335490721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3068982170280994858208776345874829946244253121 : Int) * (55398395015388260417761 : Int) * (57331145741088283736430731807357283919416757488374436848886977648335490721 : Int) = (170016686564410111001768066850968927572196326574748218704704888082081 : Int) * 14868269143826392362404440723438503456471381394881 * 3855939463195239578812641 := rfl
  have hBridge15 : (q11EdgeS002G034082P03LogP2 * (q11EdgeS002G034082P03LogY ^ 2)) = N3.frac (170016686564410111001768066850968927572196326574748218704704888082081) (57331145741088283736430731807357283919416757488374436848886977648335490721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57331145741088283736430731807357283919416757488374436848886977648335490721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57331145741088283736430731807357283919416757488374436848886977648335490721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170016686564410111001768066850968927572196326574748218704704888082081 : Int) * 57331145741088283736430731807357283919416757488374436848886977648335490721 = (170016686564410111001768066850968927572196326574748218704704888082081 : Int) * 57331145741088283736430731807357283919416757488374436848886977648335490721 := rfl
  have hBridge19 : (q11EdgeS002G034082P03LogP2 * (q11EdgeS002G034082P03LogY ^ 2)) = q11EdgeS002G034082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P03LogY ^ 2) 2 q11EdgeS002G034082P03LogP2 q11EdgeS002G034082P03LogP3 q11EdgeS002G034082P03LogP2_exact hBridge19
theorem q11EdgeS002G034082P03LogP4_exact : (q11EdgeS002G034082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P03LogP4 := by
  have hBridge1 : q11EdgeS002G034082P03LogP4 = N3.frac (9418651561502645319487783596354982636980643602266654841215074358560168295369182519118240641) (221065427333260002573580562925586988093530806877239499065741982919490188955647038836911957253004161) := rfl
  have hBridge2 : q11EdgeS002G034082P03LogP3 = N3.frac (170016686564410111001768066850968927572196326574748218704704888082081) (57331145741088283736430731807357283919416757488374436848886977648335490721) := rfl
  have hBridge3 : q11EdgeS002G034082P03LogY = N3.frac (-235368636431) (1963654619121) := rfl
  have hInt4 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235368636431 : Int) * (-235368636431 : Int) * (3855939463195239578812641 : Int) = (55398395015388260417761 : Int) * 1963654619121 * 1963654619121 := rfl
  have hBridge8 : (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) = N3.frac (55398395015388260417761) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P03LogY ^ 2) = (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) := pow_two q11EdgeS002G034082P03LogY
  have hBridge10 : (q11EdgeS002G034082P03LogY ^ 2) = N3.frac (55398395015388260417761) (3855939463195239578812641) := hBridge9.trans hBridge8
  have hInt11 : (57331145741088283736430731807357283919416757488374436848886977648335490721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (221065427333260002573580562925586988093530806877239499065741982919490188955647038836911957253004161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170016686564410111001768066850968927572196326574748218704704888082081 : Int) * (55398395015388260417761 : Int) * (221065427333260002573580562925586988093530806877239499065741982919490188955647038836911957253004161 : Int) = (9418651561502645319487783596354982636980643602266654841215074358560168295369182519118240641 : Int) * 57331145741088283736430731807357283919416757488374436848886977648335490721 * 3855939463195239578812641 := rfl
  have hBridge15 : (q11EdgeS002G034082P03LogP3 * (q11EdgeS002G034082P03LogY ^ 2)) = N3.frac (9418651561502645319487783596354982636980643602266654841215074358560168295369182519118240641) (221065427333260002573580562925586988093530806877239499065741982919490188955647038836911957253004161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (221065427333260002573580562925586988093530806877239499065741982919490188955647038836911957253004161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (221065427333260002573580562925586988093530806877239499065741982919490188955647038836911957253004161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9418651561502645319487783596354982636980643602266654841215074358560168295369182519118240641 : Int) * 221065427333260002573580562925586988093530806877239499065741982919490188955647038836911957253004161 = (9418651561502645319487783596354982636980643602266654841215074358560168295369182519118240641 : Int) * 221065427333260002573580562925586988093530806877239499065741982919490188955647038836911957253004161 := rfl
  have hBridge19 : (q11EdgeS002G034082P03LogP3 * (q11EdgeS002G034082P03LogY ^ 2)) = q11EdgeS002G034082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P03LogY ^ 2) 3 q11EdgeS002G034082P03LogP3 q11EdgeS002G034082P03LogP4 q11EdgeS002G034082P03LogP3_exact hBridge19
theorem q11EdgeS002G034082P03LogP5_exact : (q11EdgeS002G034082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P03LogP5 := by
  have hBridge1 : q11EdgeS002G034082P03LogP5 = N3.frac (521778179716427001966439425194361580460576789742788700348981495223284107763046418500559590568542711095629988424801) (852414905202436817285533031994798124635147704438263495805972849349187814197774276958860652251002086347803084479922612399201) := rfl
  have hBridge2 : q11EdgeS002G034082P03LogP4 = N3.frac (9418651561502645319487783596354982636980643602266654841215074358560168295369182519118240641) (221065427333260002573580562925586988093530806877239499065741982919490188955647038836911957253004161) := rfl
  have hBridge3 : q11EdgeS002G034082P03LogY = N3.frac (-235368636431) (1963654619121) := rfl
  have hInt4 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235368636431 : Int) * (-235368636431 : Int) * (3855939463195239578812641 : Int) = (55398395015388260417761 : Int) * 1963654619121 * 1963654619121 := rfl
  have hBridge8 : (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) = N3.frac (55398395015388260417761) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P03LogY ^ 2) = (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) := pow_two q11EdgeS002G034082P03LogY
  have hBridge10 : (q11EdgeS002G034082P03LogY ^ 2) = N3.frac (55398395015388260417761) (3855939463195239578812641) := hBridge9.trans hBridge8
  have hInt11 : (221065427333260002573580562925586988093530806877239499065741982919490188955647038836911957253004161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (852414905202436817285533031994798124635147704438263495805972849349187814197774276958860652251002086347803084479922612399201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9418651561502645319487783596354982636980643602266654841215074358560168295369182519118240641 : Int) * (55398395015388260417761 : Int) * (852414905202436817285533031994798124635147704438263495805972849349187814197774276958860652251002086347803084479922612399201 : Int) = (521778179716427001966439425194361580460576789742788700348981495223284107763046418500559590568542711095629988424801 : Int) * 221065427333260002573580562925586988093530806877239499065741982919490188955647038836911957253004161 * 3855939463195239578812641 := rfl
  have hBridge15 : (q11EdgeS002G034082P03LogP4 * (q11EdgeS002G034082P03LogY ^ 2)) = N3.frac (521778179716427001966439425194361580460576789742788700348981495223284107763046418500559590568542711095629988424801) (852414905202436817285533031994798124635147704438263495805972849349187814197774276958860652251002086347803084479922612399201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (852414905202436817285533031994798124635147704438263495805972849349187814197774276958860652251002086347803084479922612399201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (852414905202436817285533031994798124635147704438263495805972849349187814197774276958860652251002086347803084479922612399201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (521778179716427001966439425194361580460576789742788700348981495223284107763046418500559590568542711095629988424801 : Int) * 852414905202436817285533031994798124635147704438263495805972849349187814197774276958860652251002086347803084479922612399201 = (521778179716427001966439425194361580460576789742788700348981495223284107763046418500559590568542711095629988424801 : Int) * 852414905202436817285533031994798124635147704438263495805972849349187814197774276958860652251002086347803084479922612399201 := rfl
  have hBridge19 : (q11EdgeS002G034082P03LogP4 * (q11EdgeS002G034082P03LogY ^ 2)) = q11EdgeS002G034082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P03LogY ^ 2) 4 q11EdgeS002G034082P03LogP4 q11EdgeS002G034082P03LogP5 q11EdgeS002G034082P03LogP4_exact hBridge19
theorem q11EdgeS002G034082P03LogP6_exact : (q11EdgeS002G034082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P03LogP6 := by
  have hBridge1 : q11EdgeS002G034082P03LogP6 = N3.frac (28905673710340869553384267134284536524822402168762920428787900625839474429255324225529476742507859648021151047551964250094307830593290561) (3286860271985905254600748426815887731806516243079602845254412058568464954245564107046651609422755289352243333520827654228855732261389362439877099841) := rfl
  have hBridge2 : q11EdgeS002G034082P03LogP5 = N3.frac (521778179716427001966439425194361580460576789742788700348981495223284107763046418500559590568542711095629988424801) (852414905202436817285533031994798124635147704438263495805972849349187814197774276958860652251002086347803084479922612399201) := rfl
  have hBridge3 : q11EdgeS002G034082P03LogY = N3.frac (-235368636431) (1963654619121) := rfl
  have hInt4 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235368636431 : Int) * (-235368636431 : Int) * (3855939463195239578812641 : Int) = (55398395015388260417761 : Int) * 1963654619121 * 1963654619121 := rfl
  have hBridge8 : (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) = N3.frac (55398395015388260417761) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P03LogY ^ 2) = (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) := pow_two q11EdgeS002G034082P03LogY
  have hBridge10 : (q11EdgeS002G034082P03LogY ^ 2) = N3.frac (55398395015388260417761) (3855939463195239578812641) := hBridge9.trans hBridge8
  have hInt11 : (852414905202436817285533031994798124635147704438263495805972849349187814197774276958860652251002086347803084479922612399201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3286860271985905254600748426815887731806516243079602845254412058568464954245564107046651609422755289352243333520827654228855732261389362439877099841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (521778179716427001966439425194361580460576789742788700348981495223284107763046418500559590568542711095629988424801 : Int) * (55398395015388260417761 : Int) * (3286860271985905254600748426815887731806516243079602845254412058568464954245564107046651609422755289352243333520827654228855732261389362439877099841 : Int) = (28905673710340869553384267134284536524822402168762920428787900625839474429255324225529476742507859648021151047551964250094307830593290561 : Int) * 852414905202436817285533031994798124635147704438263495805972849349187814197774276958860652251002086347803084479922612399201 * 3855939463195239578812641 := rfl
  have hBridge15 : (q11EdgeS002G034082P03LogP5 * (q11EdgeS002G034082P03LogY ^ 2)) = N3.frac (28905673710340869553384267134284536524822402168762920428787900625839474429255324225529476742507859648021151047551964250094307830593290561) (3286860271985905254600748426815887731806516243079602845254412058568464954245564107046651609422755289352243333520827654228855732261389362439877099841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3286860271985905254600748426815887731806516243079602845254412058568464954245564107046651609422755289352243333520827654228855732261389362439877099841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3286860271985905254600748426815887731806516243079602845254412058568464954245564107046651609422755289352243333520827654228855732261389362439877099841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28905673710340869553384267134284536524822402168762920428787900625839474429255324225529476742507859648021151047551964250094307830593290561 : Int) * 3286860271985905254600748426815887731806516243079602845254412058568464954245564107046651609422755289352243333520827654228855732261389362439877099841 = (28905673710340869553384267134284536524822402168762920428787900625839474429255324225529476742507859648021151047551964250094307830593290561 : Int) * 3286860271985905254600748426815887731806516243079602845254412058568464954245564107046651609422755289352243333520827654228855732261389362439877099841 := rfl
  have hBridge19 : (q11EdgeS002G034082P03LogP5 * (q11EdgeS002G034082P03LogY ^ 2)) = q11EdgeS002G034082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P03LogY ^ 2) 5 q11EdgeS002G034082P03LogP5 q11EdgeS002G034082P03LogP6 q11EdgeS002G034082P03LogP5_exact hBridge19
def q11EdgeS002G034082P03LogPositive : QI := ⟨((1259392965991 : Rat) / 1099511627776), ((629696482999 : Rat) / 549755813888)⟩
theorem q11EdgeS002G034082P03LogPositive_exact : logPos q11EdgeS002G034082P03LogArgument q11EdgeS002G034082P03LogK = q11EdgeS002G034082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G034082P03LogArgument q11EdgeS002G034082P03LogK q11EdgeS002G034082P03LogDown q11EdgeS002G034082P03LogUp q11EdgeS002G034082P03LogY q11EdgeS002G034082P03LogH0 q11EdgeS002G034082P03LogP6 q11EdgeS002G034082P03LogPositive
    q11EdgeS002G034082P03LogDown_exact q11EdgeS002G034082P03LogUp_exact q11EdgeS002G034082P03LogY_exact q11EdgeS002G034082P03LogH0_exact q11EdgeS002G034082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P03LogDown = N3.frac (864142991345) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082P03LogUp = N3.frac (432071495673) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G034082P03LogY = N3.frac (-235368636431) (1963654619121) := rfl
  have hBridge7 : q11EdgeS002G034082P03LogH0 = N3.frac (329765083089438196092441984398588661340015561806352679531569148781422989029829795252480196120520774731413016507218921152644492) (328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385) := rfl
  have hBridge8 : q11EdgeS002G034082P03LogP6 = N3.frac (28905673710340869553384267134284536524822402168762920428787900625839474429255324225529476742507859648021151047551964250094307830593290561) (3286860271985905254600748426815887731806516243079602845254412058568464954245564107046651609422755289352243333520827654228855732261389362439877099841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (864142991345 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864142991344 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G034082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1963654619121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1963654619120 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-235368636431 : Int) * 1 < (0 : Int) * 1963654619121 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235368636430 rfl
  have hBridge16 : q11EdgeS002G034082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G034082P03LogY) = N3.frac (235368636431) (1963654619121) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-235368636431) (1963654619121))
  have hInt18 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (644431659413216440091437971492405703039230680269593877654473504616173906357401611135219331908591226265780573618969598171588715388993093585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-235368636431 : Int) * (329765083089438196092441984398588661340015561806352679531569148781422989029829795252480196120520774731413016507218921152644492 : Int) * (644431659413216440091437971492405703039230680269593877654473504616173906357401611135219331908591226265780573618969598171588715388993093585 : Int) = (-77616357949316485032126462292871588820457108038681633454828554366470894191787310492592181131718430886140401957188611739700836891742688052 : Int) * 1963654619121 * 328179738502938174654930217317997277984531866208731445885299546999437308466143096629161351116635803243904187524770205773692385 := rfl
  have hBridge22 : (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogH0) = N3.frac (-77616357949316485032126462292871588820457108038681633454828554366470894191787310492592181131718430886140401957188611739700836891742688052) (644431659413216440091437971492405703039230680269593877654473504616173906357401611135219331908591226265780573618969598171588715388993093585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (644431659413216440091437971492405703039230680269593877654473504616173906357401611135219331908591226265780573618969598171588715388993093585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (644431659413216440091437971492405703039230680269593877654473504616173906357401611135219331908591226265780573618969598171588715388993093585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77616357949316485032126462292871588820457108038681633454828554366470894191787310492592181131718430886140401957188611739700836891742688052 : Int) * (644431659413216440091437971492405703039230680269593877654473504616173906357401611135219331908591226265780573618969598171588715388993093585 : Int) = (-155232715898632970064252924585743177640914216077363266909657108732941788383574620985184362263436861772280803914377223479401673783485376104 : Int) * 1 * 644431659413216440091437971492405703039230680269593877654473504616173906357401611135219331908591226265780573618969598171588715388993093585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogH0)) = N3.frac (-155232715898632970064252924585743177640914216077363266909657108732941788383574620985184362263436861772280803914377223479401673783485376104) (644431659413216440091437971492405703039230680269593877654473504616173906357401611135219331908591226265780573618969598171588715388993093585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3286860271985905254600748426815887731806516243079602845254412058568464954245564107046651609422755289352243333520827654228855732261389362439877099841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6454258355490429249003425184980691966792021250570377377182000413213048594230709878526481138279422192383367529891752199285447587901396080516157889750328944659761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235368636431 : Int) * (28905673710340869553384267134284536524822402168762920428787900625839474429255324225529476742507859648021151047551964250094307830593290561 : Int) * (6454258355490429249003425184980691966792021250570377377182000413213048594230709878526481138279422192383367529891752199285447587901396080516157889750328944659761 : Int) = (6803489006322334930990898916764799332616264182903625723437162008414968621107517637709674059881002620655065929509393066160356697241508545079953027791 : Int) * 1963654619121 * 3286860271985905254600748426815887731806516243079602845254412058568464954245564107046651609422755289352243333520827654228855732261389362439877099841 := rfl
  have hBridge32 : ((-q11EdgeS002G034082P03LogY) * q11EdgeS002G034082P03LogP6) = N3.frac (6803489006322334930990898916764799332616264182903625723437162008414968621107517637709674059881002620655065929509393066160356697241508545079953027791) (6454258355490429249003425184980691966792021250570377377182000413213048594230709878526481138279422192383367529891752199285447587901396080516157889750328944659761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1963654619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-235368636431 : Int) * (-235368636431 : Int) * (3855939463195239578812641 : Int) = (55398395015388260417761 : Int) * 1963654619121 * 1963654619121 := rfl
  have hBridge37 : (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) = N3.frac (55398395015388260417761) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G034082P03LogY ^ 2) = (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogY) := pow_two q11EdgeS002G034082P03LogY
  have hBridge39 : (q11EdgeS002G034082P03LogY ^ 2) = N3.frac (55398395015388260417761) (3855939463195239578812641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3855939463195239578812641 - (55398395015388260417761 : Int) * 1) * (3855939463195239578812641 : Int) = (3800541068179851318394880 : Int) * 1 * 3855939463195239578812641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G034082P03LogY ^ 2)) = N3.frac (3800541068179851318394880) (3855939463195239578812641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6454258355490429249003425184980691966792021250570377377182000413213048594230709878526481138279422192383367529891752199285447587901396080516157889750328944659761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3855939463195239578812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6361529836974596743119841410052740758622003206117953899417788398590653368703344331343348527445525191468816494718682336588518879441509565924140496849260228116480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3800541068179851318394880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6803489006322334930990898916764799332616264182903625723437162008414968621107517637709674059881002620655065929509393066160356697241508545079953027791 : Int) * 3855939463195239578812641 * (6361529836974596743119841410052740758622003206117953899417788398590653368703344331343348527445525191468816494718682336588518879441509565924140496849260228116480 : Int) = (6803489006322334930990898916764799332616264182903625723437162008414968621107517637709674059881002620655065929509393066160356697241508545079953027791 : Int) * 6454258355490429249003425184980691966792021250570377377182000413213048594230709878526481138279422192383367529891752199285447587901396080516157889750328944659761 * (3800541068179851318394880 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G034082P03LogY) * q11EdgeS002G034082P03LogP6) / ((1 : Rat) - (q11EdgeS002G034082P03LogY ^ 2))) = N3.frac (6803489006322334930990898916764799332616264182903625723437162008414968621107517637709674059881002620655065929509393066160356697241508545079953027791) (6361529836974596743119841410052740758622003206117953899417788398590653368703344331343348527445525191468816494718682336588518879441509565924140496849260228116480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6361529836974596743119841410052740758622003206117953899417788398590653368703344331343348527445525191468816494718682336588518879441509565924140496849260228116480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3180764918487298371559920705026370379311001603058976949708894199295326684351672165671674263722762595734408247359341168294259439720754782962070248424630114058240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6803489006322334930990898916764799332616264182903625723437162008414968621107517637709674059881002620655065929509393066160356697241508545079953027791 : Int) * (3180764918487298371559920705026370379311001603058976949708894199295326684351672165671674263722762595734408247359341168294259439720754782962070248424630114058240 : Int) = (6803489006322334930990898916764799332616264182903625723437162008414968621107517637709674059881002620655065929509393066160356697241508545079953027791 : Int) * 1 * 6361529836974596743119841410052740758622003206117953899417788398590653368703344331343348527445525191468816494718682336588518879441509565924140496849260228116480 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G034082P03LogY) * q11EdgeS002G034082P03LogP6) / ((1 : Rat) - (q11EdgeS002G034082P03LogY ^ 2)))) = N3.frac (6803489006322334930990898916764799332616264182903625723437162008414968621107517637709674059881002620655065929509393066160356697241508545079953027791) (3180764918487298371559920705026370379311001603058976949708894199295326684351672165671674263722762595734408247359341168294259439720754782962070248424630114058240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G034082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G034082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G034082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G034082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((432071495673 : Int) * 1099511627776 - (864142991345 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G034082P03LogUp - q11EdgeS002G034082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (864142991345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (864142991345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (864142991345 : Int) = (1 : Int) * 1099511627776 * (864142991345 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G034082P03LogUp - q11EdgeS002G034082P03LogDown) / q11EdgeS002G034082P03LogDown) = N3.frac (1) (864142991345) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (644431659413216440091437971492405703039230680269593877654473504616173906357401611135219331908591226265780573618969598171588715388993093585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3180764918487298371559920705026370379311001603058976949708894199295326684351672165671674263722762595734408247359341168294259439720754782962070248424630114058240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (244918898723521974610113894287030519206947123435541225127584853345740154695078756756718918306652719871549435046669269958657976858498118288079409128696518782484480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-155232715898632970064252924585743177640914216077363266909657108732941788383574620985184362263436861772280803914377223479401673783485376104 : Int) * 3180764918487298371559920705026370379311001603058976949708894199295326684351672165671674263722762595734408247359341168294259439720754782962070248424630114058240 - (6803489006322334930990898916764799332616264182903625723437162008414968621107517637709674059881002620655065929509393066160356697241508545079953027791 : Int) * 644431659413216440091437971492405703039230680269593877654473504616173906357401611135219331908591226265780573618969598171588715388993093585) * (244918898723521974610113894287030519206947123435541225127584853345740154695078756756718918306652719871549435046669269958657976858498118288079409128696518782484480 : Int) = (-58996831190308862293526302544244944648209544012180430293892785850785015072259449928950761544705948937739901509266466066974069258467880160646582512136437421934659 : Int) * 644431659413216440091437971492405703039230680269593877654473504616173906357401611135219331908591226265780573618969598171588715388993093585 * 3180764918487298371559920705026370379311001603058976949708894199295326684351672165671674263722762595734408247359341168294259439720754782962070248424630114058240 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P03LogY) * q11EdgeS002G034082P03LogP6) / ((1 : Rat) - (q11EdgeS002G034082P03LogY ^ 2))))) = N3.frac (-58996831190308862293526302544244944648209544012180430293892785850785015072259449928950761544705948937739901509266466066974069258467880160646582512136437421934659) (244918898723521974610113894287030519206947123435541225127584853345740154695078756756718918306652719871549435046669269958657976858498118288079409128696518782484480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G034082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (244918898723521974610113894287030519206947123435541225127584853345740154695078756756718918306652719871549435046669269958657976858498118288079409128696518782484480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23357286331512639485370053700163890762991630881837961685904012045454040021427035976097003775277397143511718277613570209375188527917682484443608200902606848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-58996831190308862293526302544244944648209544012180430293892785850785015072259449928950761544705948937739901509266466066974069258467880160646582512136437421934659 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 244918898723521974610113894287030519206947123435541225127584853345740154695078756756718918306652719871549435046669269958657976858498118288079409128696518782484480) * (23357286331512639485370053700163890762991630881837961685904012045454040021427035976097003775277397143511718277613570209375188527917682484443608200902606848000000000000000000000 : Int) = (26753698066883394956604441154634453794915885105099347174083025310677643148828680755418320320869138270252362307853338762938351977730852755827395108849510468704858358252606253357 : Int) * 244918898723521974610113894287030519206947123435541225127584853345740154695078756756718918306652719871549435046669269958657976858498118288079409128696518782484480 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P03LogY) * q11EdgeS002G034082P03LogP6) / ((1 : Rat) - (q11EdgeS002G034082P03LogY ^ 2))))) + ((q11EdgeS002G034082P03LogK : Rat) * L2.lo)) = N3.frac (26753698066883394956604441154634453794915885105099347174083025310677643148828680755418320320869138270252362307853338762938351977730852755827395108849510468704858358252606253357) (23357286331512639485370053700163890762991630881837961685904012045454040021427035976097003775277397143511718277613570209375188527917682484443608200902606848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (644431659413216440091437971492405703039230680269593877654473504616173906357401611135219331908591226265780573618969598171588715388993093585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3180764918487298371559920705026370379311001603058976949708894199295326684351672165671674263722762595734408247359341168294259439720754782962070248424630114058240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (16327926581568131640674259619135367947129808229036081675172323556382676979671917117114594553776847991436629003111284663910531790566541219205293941913101252165632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-155232715898632970064252924585743177640914216077363266909657108732941788383574620985184362263436861772280803914377223479401673783485376104 : Int) * 3180764918487298371559920705026370379311001603058976949708894199295326684351672165671674263722762595734408247359341168294259439720754782962070248424630114058240 + (6803489006322334930990898916764799332616264182903625723437162008414968621107517637709674059881002620655065929509393066160356697241508545079953027791 : Int) * 644431659413216440091437971492405703039230680269593877654473504616173906357401611135219331908591226265780573618969598171588715388993093585) * (16327926581568131640674259619135367947129808229036081675172323556382676979671917117114594553776847991436629003111284663910531790566541219205293941913101252165632 : Int) = (-3933122079284074999103510864324823081001850994330501707315041832625046141530902984086680255233243942167881807045705727588641515085279015284759346412941643710323 : Int) * 644431659413216440091437971492405703039230680269593877654473504616173906357401611135219331908591226265780573618969598171588715388993093585 * 3180764918487298371559920705026370379311001603058976949708894199295326684351672165671674263722762595734408247359341168294259439720754782962070248424630114058240 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P03LogY) * q11EdgeS002G034082P03LogP6) / ((1 : Rat) - (q11EdgeS002G034082P03LogY ^ 2))))) = N3.frac (-3933122079284074999103510864324823081001850994330501707315041832625046141530902984086680255233243942167881807045705727588641515085279015284759346412941643710323) (16327926581568131640674259619135367947129808229036081675172323556382676979671917117114594553776847991436629003111284663910531790566541219205293941913101252165632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16327926581568131640674259619135367947129808229036081675172323556382676979671917117114594553776847991436629003111284663910531790566541219205293941913101252165632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (864142991345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (81639632907840658203371298095676839735649041145180408375861617781913384898359585585572972768884239957183145015556423319552658952832706096026469709565506260828160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3933122079284074999103510864324823081001850994330501707315041832625046141530902984086680255233243942167881807045705727588641515085279015284759346412941643710323 : Int) * 864142991345 + (1 : Int) * 16327926581568131640674259619135367947129808229036081675172323556382676979671917117114594553776847991436629003111284663910531790566541219205293941913101252165632) * (81639632907840658203371298095676839735649041145180408375861617781913384898359585585572972768884239957183145015556423319552658952832706096026469709565506260828160 : Int) = (-19665610396325900315139979062817083278300434907843061843821878367000122180194675877516584844128213047523462587757797928008936606616061724182017455083206184762687 : Int) * 16327926581568131640674259619135367947129808229036081675172323556382676979671917117114594553776847991436629003111284663910531790566541219205293941913101252165632 * 864142991345 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P03LogY) * q11EdgeS002G034082P03LogP6) / ((1 : Rat) - (q11EdgeS002G034082P03LogY ^ 2))))) + ((q11EdgeS002G034082P03LogUp - q11EdgeS002G034082P03LogDown) / q11EdgeS002G034082P03LogDown)) = N3.frac (-19665610396325900315139979062817083278300434907843061843821878367000122180194675877516584844128213047523462587757797928008936606616061724182017455083206184762687) (81639632907840658203371298095676839735649041145180408375861617781913384898359585585572972768884239957183145015556423319552658952832706096026469709565506260828160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G034082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (81639632907840658203371298095676839735649041145180408375861617781913384898359585585572972768884239957183145015556423319552658952832706096026469709565506260828160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7785762110504213161790017900054630254330543627279320561968004015151346673809011992032334591759132381170572759204523403125062842639227494814536066967535616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19665610396325900315139979062817083278300434907843061843821878367000122180194675877516584844128213047523462587757797928008936606616061724182017455083206184762687 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 81639632907840658203371298095676839735649041145180408375861617781913384898359585585572972768884239957183145015556423319552658952832706096026469709565506260828160) * (7785762110504213161790017900054630254330543627279320561968004015151346673809011992032334591759132381170572759204523403125062842639227494814536066967535616000000000000000000000 : Int) = (8917899355670114798506443914885855006761730781455734139282031646675966084995028798453893464707318707064449379469636382724724195566943490376870239167965507397632992963417103601 : Int) * 81639632907840658203371298095676839735649041145180408375861617781913384898359585585572972768884239957183145015556423319552658952832706096026469709565506260828160 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P03LogY) * q11EdgeS002G034082P03LogP6) / ((1 : Rat) - (q11EdgeS002G034082P03LogY ^ 2))))) + ((q11EdgeS002G034082P03LogUp - q11EdgeS002G034082P03LogDown) / q11EdgeS002G034082P03LogDown)) + ((q11EdgeS002G034082P03LogK : Rat) * L2.hi)) = N3.frac (8917899355670114798506443914885855006761730781455734139282031646675966084995028798453893464707318707064449379469636382724724195566943490376870239167965507397632992963417103601) (7785762110504213161790017900054630254330543627279320561968004015151346673809011992032334591759132381170572759204523403125062842639227494814536066967535616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23357286331512639485370053700163890762991630881837961685904012045454040021427035976097003775277397143511718277613570209375188527917682484443608200902606848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1259392965991 : Int) * 23357286331512639485370053700163890762991630881837961685904012045454040021427035976097003775277397143511718277613570209375188527917682484443608200902606848000000000000000000000 ≤ (26753698066883394956604441154634453794915885105099347174083025310677643148828680755418320320869138270252362307853338762938351977730852755827395108849510468704858358252606253357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839376935966194022586627498067272319394628502500333462829361321264974811975343335679215257937916308572408178968008674631565197929216308360516439923813633842064622951734444032 rfl
  have hInt115 : (26753698066883394956604441154634453794915885105099347174083025310677643148828680755418320320869138270252362307853338762938351977730852755827395108849510468704858358252606253357 : Int) * 1099511627776 < ((1259392965991 : Int)+1) * 23357286331512639485370053700163890762991630881837961685904012045454040021427035976097003775277397143511718277613570209375188527917682484443608200902606848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21517909395546445462783426202096618443597002379337628223074650724189065209451692640417788517339480834939310098645561534743623329988466176083091760978793214157935377048265555967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P03LogY) * q11EdgeS002G034082P03LogP6) / ((1 : Rat) - (q11EdgeS002G034082P03LogY ^ 2))))) + ((q11EdgeS002G034082P03LogK : Rat) * L2.lo))) = N3.frac (1259392965991) 1099511627776 := root129_rdn_cert (1259392965991 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7785762110504213161790017900054630254330543627279320561968004015151346673809011992032334591759132381170572759204523403125062842639227494814536066967535616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1259392965998 : Int)-1) * 7785762110504213161790017900054630254330543627279320561968004015151346673809011992032334591759132381170572759204523403125062842639227494814536066967535616000000000000000000000 < (8917899355670114798506443914885855006761730781455734139282031646675966084995028798453893464707318707064449379469636382724724195566943490376870239167965507397632992963417103601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426014391150529623874131387596305712768356251247507729577755353141992902294642021396515691075665771936203736021034270029406165969073560124489969018772630649493599574741221375 rfl
  have hInt119 : (8917899355670114798506443914885855006761730781455734139282031646675966084995028798453893464707318707064449379469636382724724195566943490376870239167965507397632992963417103601 : Int) * 1099511627776 ≤ (1259392965998 : Int) * 7785762110504213161790017900054630254330543627279320561968004015151346673809011992032334591759132381170572759204523403125062842639227494814536066967535616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7359747719353683537915886512458324541562187376031812832390248662009353771514369970635818900683466609234369023183489133095656676670153934690046097948762985350506400425258778624 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P03LogY) * q11EdgeS002G034082P03LogP6) / ((1 : Rat) - (q11EdgeS002G034082P03LogY ^ 2))))) + ((q11EdgeS002G034082P03LogUp - q11EdgeS002G034082P03LogDown) / q11EdgeS002G034082P03LogDown)) + ((q11EdgeS002G034082P03LogK : Rat) * L2.hi))) = N3.frac (1259392965998) 1099511627776 := root129_rup_cert (1259392965998 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G034082P03LogPositive.lo = N3.frac (1259392965991) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G034082P03LogPositive.hi = N3.frac (629696482999) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1259392965991 : Int) * 1099511627776 = (1259392965991 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P03LogY) * q11EdgeS002G034082P03LogP6) / ((1 : Rat) - (q11EdgeS002G034082P03LogY ^ 2))))) + ((q11EdgeS002G034082P03LogK : Rat) * L2.lo))) = q11EdgeS002G034082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1259392965998 : Int) * 549755813888 = (629696482999 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G034082P03LogY * q11EdgeS002G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P03LogY) * q11EdgeS002G034082P03LogP6) / ((1 : Rat) - (q11EdgeS002G034082P03LogY ^ 2))))) + ((q11EdgeS002G034082P03LogUp - q11EdgeS002G034082P03LogDown) / q11EdgeS002G034082P03LogDown)) + ((q11EdgeS002G034082P03LogK : Rat) * L2.hi))) = q11EdgeS002G034082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G034082P03LogValue : QI := ⟨((1259392965991 : Rat) / 1099511627776), ((629696482999 : Rat) / 549755813888)⟩
theorem q11EdgeS002G034082P03LogValue_exact : logI q11EdgeS002G034082P03LogArgument = q11EdgeS002G034082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G034082P03LogArgument q11EdgeS002G034082P03LogK q11EdgeS002G034082P03LogPositive q11EdgeS002G034082P03LogValue q11EdgeS002G034082P03LogK_exact q11EdgeS002G034082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P03LogArgument = N3.frac (19486479780115292636644623635868248214081) (6198514400172345799224117070737376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6198514400172345799224117070737376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6198514400172345799224117070737376562499 rfl
  have hInt7 : (0 : Int) * 6198514400172345799224117070737376562500 < (19486479780115292636644623635868248214081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19486479780115292636644623635868248214080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G034082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P03LogPositive.lo = N3.frac (1259392965991) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G034082P03LogPositive.hi = N3.frac (629696482999) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G034082P03LogValue.lo = N3.frac (1259392965991) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G034082P03LogValue.hi = N3.frac (629696482999) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1259392965991 : Int) * 1099511627776 = (1259392965991 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G034082P03LogPositive.lo = q11EdgeS002G034082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (629696482999 : Int) * 549755813888 = (629696482999 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G034082P03LogPositive.hi = q11EdgeS002G034082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G034082P03AtanMagnitude : Rat := ((46234126433651947253 : Rat) / 5250711659375000000)
def q11EdgeS002G034082P03AtanReduced : Rat := ((5250711659375000000 : Rat) / 46234126433651947253)
def q11EdgeS002G034082P03AtanRatio : Rat := ((5250711659375000000 : Rat) / 46234126433651947253)
def q11EdgeS002G034082P03AtanDown : Rat := ((124869203095 : Rat) / 1099511627776)
def q11EdgeS002G034082P03AtanUp : Rat := ((15608650387 : Rat) / 137438953472)
def q11EdgeS002G034082P03AtanIndex : Nat := 0
theorem q11EdgeS002G034082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G034082P03AtanArgument = q11EdgeS002G034082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G034082P03AtanArgument = N3.frac (46234126433651947253) (5250711659375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5250711659375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5250711659374999999 rfl
  have hInt5 : (0 : Int) * 5250711659375000000 ≤ (46234126433651947253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46234126433651947253 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G034082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G034082P03AtanMagnitude = N3.frac (46234126433651947253) (5250711659375000000) := rfl
  have hInt8 : (5250711659375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5250711659375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (46234126433651947253 : Int) * 5250711659375000000 = (46234126433651947253 : Int) * 5250711659375000000 := rfl
  have hBridge11 : q11EdgeS002G034082P03AtanArgument = q11EdgeS002G034082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G034082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G034082P03AtanMagnitude = q11EdgeS002G034082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G034082P03AtanMagnitude = N3.frac (46234126433651947253) (5250711659375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5250711659375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5250711659374999999 rfl
  have hInt5 : (1 : Int) * 5250711659375000000 < (46234126433651947253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40983414774276947252 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G034082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5250711659375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46234126433651947253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (46234126433651947253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5250711659375000000 * (46234126433651947253 : Int) = (5250711659375000000 : Int) * 1 * (46234126433651947253 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G034082P03AtanMagnitude) = N3.frac (5250711659375000000) (46234126433651947253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G034082P03AtanReduced = N3.frac (5250711659375000000) (46234126433651947253) := rfl
  have hInt14 : (46234126433651947253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (46234126433651947253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5250711659375000000 : Int) * 46234126433651947253 = (5250711659375000000 : Int) * 46234126433651947253 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G034082P03AtanMagnitude) = q11EdgeS002G034082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G034082P03AtanIndex_exact : atIdx q11EdgeS002G034082P03AtanReduced = q11EdgeS002G034082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G034082P03AtanReduced = N3.frac (5250711659375000000) (46234126433651947253) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (46234126433651947253 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46234126433651947252 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5250711659375000000 : Int) * 8 < (1 : Int) * 46234126433651947253 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4228433158651947252 rfl
  have hBridge13 : q11EdgeS002G034082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G034082P03AtanIndex]
theorem q11EdgeS002G034082P03AtanRatio_exact : (q11EdgeS002G034082P03AtanReduced - (q11EdgeS002G034082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G034082P03AtanReduced * ((q11EdgeS002G034082P03AtanIndex : Rat) / 4)) = q11EdgeS002G034082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G034082P03AtanReduced = N3.frac (5250711659375000000) (46234126433651947253) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G034082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G034082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G034082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G034082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (46234126433651947253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46234126433651947253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5250711659375000000 : Int) * 1 - (0 : Int) * 46234126433651947253) * (46234126433651947253 : Int) = (5250711659375000000 : Int) * 46234126433651947253 * 1 := rfl
  have hBridge16 : (q11EdgeS002G034082P03AtanReduced - ((q11EdgeS002G034082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5250711659375000000) (46234126433651947253) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (46234126433651947253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5250711659375000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 46234126433651947253 * 1 := rfl
  have hBridge22 : (q11EdgeS002G034082P03AtanReduced * ((q11EdgeS002G034082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G034082P03AtanReduced * ((q11EdgeS002G034082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (46234126433651947253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46234126433651947253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5250711659375000000 : Int) * 1 * (46234126433651947253 : Int) = (5250711659375000000 : Int) * 46234126433651947253 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082P03AtanReduced - ((q11EdgeS002G034082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P03AtanReduced * ((q11EdgeS002G034082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5250711659375000000) (46234126433651947253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G034082P03AtanRatio = N3.frac (5250711659375000000) (46234126433651947253) := rfl
  have hInt35 : (46234126433651947253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (46234126433651947253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5250711659375000000 : Int) * 46234126433651947253 = (5250711659375000000 : Int) * 46234126433651947253 := rfl
  have hBridge38 : ((q11EdgeS002G034082P03AtanReduced - ((q11EdgeS002G034082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P03AtanReduced * ((q11EdgeS002G034082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G034082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G034082P03AtanDown_exact : rdn q11EdgeS002G034082P03AtanRatio = q11EdgeS002G034082P03AtanDown := by
  have hBridge1 : q11EdgeS002G034082P03AtanRatio = N3.frac (5250711659375000000) (46234126433651947253) := rfl
  have hInt2 : 0 < (46234126433651947253 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124869203095 : Int) * 46234126433651947253 ≤ (5250711659375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18235256722915651965 rfl
  have hInt4 : (5250711659375000000 : Int) * 1099511627776 < ((124869203095 : Int)+1) * 46234126433651947253 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27998869710736295287 rfl
  have hBridge5 : (rdn q11EdgeS002G034082P03AtanRatio) = N3.frac (124869203095) 1099511627776 := root129_rdn_cert (124869203095 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P03AtanDown = N3.frac (124869203095) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124869203095 : Int) * 1099511627776 = (124869203095 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G034082P03AtanRatio) = q11EdgeS002G034082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G034082P03AtanUp_exact : rup q11EdgeS002G034082P03AtanRatio = q11EdgeS002G034082P03AtanUp := by
  have hBridge1 : q11EdgeS002G034082P03AtanRatio = N3.frac (5250711659375000000) (46234126433651947253) := rfl
  have hInt2 : 0 < (46234126433651947253 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124869203096 : Int)-1) * 46234126433651947253 < (5250711659375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18235256722915651964 rfl
  have hInt4 : (5250711659375000000 : Int) * 1099511627776 ≤ (124869203096 : Int) * 46234126433651947253 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27998869710736295288 rfl
  have hBridge5 : (rup q11EdgeS002G034082P03AtanRatio) = N3.frac (124869203096) 1099511627776 := root129_rup_cert (124869203096 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P03AtanUp = N3.frac (15608650387) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124869203096 : Int) * 137438953472 = (15608650387 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G034082P03AtanRatio) = q11EdgeS002G034082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G034082P03AtanH0 : Rat := ((254552100939976353878302361998646319333243894508673760681645796454057586422798577479992272882263527259992526969689607759399 : Rat) / (99 * 2 ^ 400))
def q11EdgeS002G034082P03AtanH1 : Rat := ((69947072584762818556883751308786431432750207721492194733088431438373847936168268751030665527434313 : Rat) / (99 * 2 ^ 320))
def q11EdgeS002G034082P03AtanH2 : Rat := ((173322402971825471634655732557869606677151383157075645840422147027049785699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G034082P03AtanH3 : Rat := ((143252532092554899023134644077943371309443060647199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G034082P03AtanH4 : Rat := ((13157853154826697703556711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G034082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P03AtanP1 : Rat := ((15592317881580357579025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G034082P03AtanP2 : Rat := ((243120376920250569874947571011581759119950625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G034082P03AtanP3 : Rat := ((3790810200430179425022667051650404690130526813983330884302535640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G034082P03AtanP4 : Rat := ((59107517673844705971284164244410677166652940962247908836261181111676309475686902437890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G034082P03AtanP5 : Rat := ((921623204761715830792611459801572894624127717275194962181739565727851422324402144766580801907521198552744140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G034082P03AtanP6 : Rat := ((14370241975685497104597177318913394290440627332108855205937688420320223318448928857953801275731212100502595890216102938848379150390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G034082P03AtanH6_exact : hsum (-q11EdgeS002G034082P03AtanDown ^ 2) 6 0 = q11EdgeS002G034082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G034082P03AtanDown = N3.frac (124869203095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124869203095 : Int) * (124869203095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15592317881580357579025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P03AtanDown ^ 2) = (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) := pow_two q11EdgeS002G034082P03AtanDown
  have hBridge8 : (q11EdgeS002G034082P03AtanDown ^ 2) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P03AtanDown ^ 2)) = N3.frac (-15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G034082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G034082P03AtanH5_exact : hsum (-q11EdgeS002G034082P03AtanDown ^ 2) 5 1 = q11EdgeS002G034082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G034082P03AtanDown = N3.frac (124869203095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124869203095 : Int) * (124869203095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15592317881580357579025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P03AtanDown ^ 2) = (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) := pow_two q11EdgeS002G034082P03AtanDown
  have hBridge8 : (q11EdgeS002G034082P03AtanDown ^ 2) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P03AtanDown ^ 2)) = N3.frac (-15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15592317881580357579025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH6)) = q11EdgeS002G034082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P03AtanDown ^ 2) 5 0 q11EdgeS002G034082P03AtanH6 q11EdgeS002G034082P03AtanH5 q11EdgeS002G034082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e8f9d0deb0467f07 : q11EdgeS002G034082P03AtanH4 = N3.frac (13157853154826697703556711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P03AtanH4_exact : hsum (-q11EdgeS002G034082P03AtanDown ^ 2) 4 2 = q11EdgeS002G034082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G034082P03AtanDown = N3.frac (124869203095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124869203095 : Int) * (124869203095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15592317881580357579025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P03AtanDown ^ 2) = (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) := pow_two q11EdgeS002G034082P03AtanDown
  have hBridge8 : (q11EdgeS002G034082P03AtanDown ^ 2) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P03AtanDown ^ 2)) = N3.frac (-15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P03AtanH4 = N3.frac (13157853154826697703556711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8f9d0deb0467f07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15592317881580357579025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15592317881580357579025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH5) = N3.frac (-15592317881580357579025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15592317881580357579025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13157853154826697703556711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH5)) = N3.frac (13157853154826697703556711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13157853154826697703556711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13157853154826697703556711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH5)) = q11EdgeS002G034082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P03AtanDown ^ 2) 4 1 q11EdgeS002G034082P03AtanH5 q11EdgeS002G034082P03AtanH4 q11EdgeS002G034082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bb236c8c5b71d55b : q11EdgeS002G034082P03AtanH3 = N3.frac (143252532092554899023134644077943371309443060647199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P03AtanH3_exact : hsum (-q11EdgeS002G034082P03AtanDown ^ 2) 3 3 = q11EdgeS002G034082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G034082P03AtanDown = N3.frac (124869203095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124869203095 : Int) * (124869203095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15592317881580357579025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P03AtanDown ^ 2) = (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) := pow_two q11EdgeS002G034082P03AtanDown
  have hBridge8 : (q11EdgeS002G034082P03AtanDown ^ 2) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P03AtanDown ^ 2)) = N3.frac (-15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P03AtanH3 = N3.frac (143252532092554899023134644077943371309443060647199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb236c8c5b71d55b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P03AtanH4 = N3.frac (13157853154826697703556711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8f9d0deb0467f07
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15592317881580357579025 : Int) * (13157853154826697703556711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-205161429029212839861450622995521090927751586775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH4) = N3.frac (-205161429029212839861450622995521090927751586775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-205161429029212839861450622995521090927751586775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143252532092554899023134644077943371309443060647199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH4)) = N3.frac (143252532092554899023134644077943371309443060647199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143252532092554899023134644077943371309443060647199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143252532092554899023134644077943371309443060647199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH4)) = q11EdgeS002G034082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P03AtanDown ^ 2) 3 2 q11EdgeS002G034082P03AtanH4 q11EdgeS002G034082P03AtanH3 q11EdgeS002G034082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0c1e7e01b40cce4b : q11EdgeS002G034082P03AtanH2 = N3.frac (173322402971825471634655732557869606677151383157075645840422147027049785699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P03AtanH2_exact : hsum (-q11EdgeS002G034082P03AtanDown ^ 2) 2 4 = q11EdgeS002G034082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G034082P03AtanDown = N3.frac (124869203095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124869203095 : Int) * (124869203095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15592317881580357579025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P03AtanDown ^ 2) = (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) := pow_two q11EdgeS002G034082P03AtanDown
  have hBridge8 : (q11EdgeS002G034082P03AtanDown ^ 2) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P03AtanDown ^ 2)) = N3.frac (-15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P03AtanH2 = N3.frac (173322402971825471634655732557869606677151383157075645840422147027049785699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c1e7e01b40cce4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P03AtanH3 = N3.frac (143252532092554899023134644077943371309443060647199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb236c8c5b71d55b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15592317881580357579025 : Int) * (143252532092554899023134644077943371309443060647199 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-319091288246915398818144003135865277953904526722126202723373380183914425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH3) = N3.frac (-319091288246915398818144003135865277953904526722126202723373380183914425) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-319091288246915398818144003135865277953904526722126202723373380183914425 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173322402971825471634655732557869606677151383157075645840422147027049785699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH3)) = N3.frac (173322402971825471634655732557869606677151383157075645840422147027049785699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173322402971825471634655732557869606677151383157075645840422147027049785699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173322402971825471634655732557869606677151383157075645840422147027049785699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH3)) = q11EdgeS002G034082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P03AtanDown ^ 2) 2 3 q11EdgeS002G034082P03AtanH3 q11EdgeS002G034082P03AtanH2 q11EdgeS002G034082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_be6e29e8f074d95f : q11EdgeS002G034082P03AtanH1 = N3.frac (69947072584762818556883751308786431432750207721492194733088431438373847936168268751030665527434313) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P03AtanH1_exact : hsum (-q11EdgeS002G034082P03AtanDown ^ 2) 1 5 = q11EdgeS002G034082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G034082P03AtanDown = N3.frac (124869203095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124869203095 : Int) * (124869203095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15592317881580357579025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P03AtanDown ^ 2) = (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) := pow_two q11EdgeS002G034082P03AtanDown
  have hBridge8 : (q11EdgeS002G034082P03AtanDown ^ 2) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P03AtanDown ^ 2)) = N3.frac (-15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P03AtanH1 = N3.frac (69947072584762818556883751308786431432750207721492194733088431438373847936168268751030665527434313) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be6e29e8f074d95f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P03AtanH2 = N3.frac (173322402971825471634655732557869606677151383157075645840422147027049785699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c1e7e01b40cce4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15592317881580357579025 : Int) * (173322402971825471634655732557869606677151383157075645840422147027049785699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-540499600627214162151964994808788349139041516277346675163941619759403014592869399727083341472695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH2) = N3.frac (-540499600627214162151964994808788349139041516277346675163941619759403014592869399727083341472695) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-540499600627214162151964994808788349139041516277346675163941619759403014592869399727083341472695 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (69947072584762818556883751308786431432750207721492194733088431438373847936168268751030665527434313 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH2)) = N3.frac (69947072584762818556883751308786431432750207721492194733088431438373847936168268751030665527434313) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (69947072584762818556883751308786431432750207721492194733088431438373847936168268751030665527434313 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (69947072584762818556883751308786431432750207721492194733088431438373847936168268751030665527434313 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH2)) = q11EdgeS002G034082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P03AtanDown ^ 2) 1 4 q11EdgeS002G034082P03AtanH2 q11EdgeS002G034082P03AtanH1 q11EdgeS002G034082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_235577f4a548a965 : q11EdgeS002G034082P03AtanH0 = N3.frac (254552100939976353878302361998646319333243894508673760681645796454057586422798577479992272882263527259992526969689607759399) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P03AtanH0_exact : hsum (-q11EdgeS002G034082P03AtanDown ^ 2) 0 6 = q11EdgeS002G034082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G034082P03AtanDown = N3.frac (124869203095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124869203095 : Int) * (124869203095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15592317881580357579025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P03AtanDown ^ 2) = (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) := pow_two q11EdgeS002G034082P03AtanDown
  have hBridge8 : (q11EdgeS002G034082P03AtanDown ^ 2) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P03AtanDown ^ 2)) = N3.frac (-15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P03AtanH0 = N3.frac (254552100939976353878302361998646319333243894508673760681645796454057586422798577479992272882263527259992526969689607759399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_235577f4a548a965
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P03AtanH1 = N3.frac (69947072584762818556883751308786431432750207721492194733088431438373847936168268751030665527434313) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be6e29e8f074d95f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15592317881580357579025 : Int) * (69947072584762818556883751308786431432750207721492194733088431438373847936168268751030665527434313 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-1090636990627596497633636029651856225396978981419367088589479843466528156868700788342617092470118052161887055612394084825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH1) = N3.frac (-1090636990627596497633636029651856225396978981419367088589479843466528156868700788342617092470118052161887055612394084825) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-1090636990627596497633636029651856225396978981419367088589479843466528156868700788342617092470118052161887055612394084825 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (254552100939976353878302361998646319333243894508673760681645796454057586422798577479992272882263527259992526969689607759399 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH1)) = N3.frac (254552100939976353878302361998646319333243894508673760681645796454057586422798577479992272882263527259992526969689607759399) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (254552100939976353878302361998646319333243894508673760681645796454057586422798577479992272882263527259992526969689607759399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (254552100939976353878302361998646319333243894508673760681645796454057586422798577479992272882263527259992526969689607759399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P03AtanDown ^ 2)) * q11EdgeS002G034082P03AtanH1)) = q11EdgeS002G034082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P03AtanDown ^ 2) 0 5 q11EdgeS002G034082P03AtanH1 q11EdgeS002G034082P03AtanH0 q11EdgeS002G034082P03AtanH1_exact hBridge33
theorem q11EdgeS002G034082P03AtanP0_exact : (q11EdgeS002G034082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G034082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a94ced9e85a5128b : q11EdgeS002G034082P03AtanP1 = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P03AtanP1_exact : (q11EdgeS002G034082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G034082P03AtanP1 = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a94ced9e85a5128b
  have hBridge2 : q11EdgeS002G034082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P03AtanDown = N3.frac (124869203095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124869203095 : Int) * (124869203095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15592317881580357579025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P03AtanDown ^ 2) = (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) := pow_two q11EdgeS002G034082P03AtanDown
  have hBridge10 : (q11EdgeS002G034082P03AtanDown ^ 2) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15592317881580357579025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15592317881580357579025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P03AtanP0 * (q11EdgeS002G034082P03AtanDown ^ 2)) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15592317881580357579025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15592317881580357579025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P03AtanP0 * (q11EdgeS002G034082P03AtanDown ^ 2)) = q11EdgeS002G034082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P03AtanDown ^ 2) 0 q11EdgeS002G034082P03AtanP0 q11EdgeS002G034082P03AtanP1 q11EdgeS002G034082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_18fd4e42684154cd : q11EdgeS002G034082P03AtanP2 = N3.frac (243120376920250569874947571011581759119950625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P03AtanP2_exact : (q11EdgeS002G034082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G034082P03AtanP2 = N3.frac (243120376920250569874947571011581759119950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_18fd4e42684154cd
  have hBridge2 : q11EdgeS002G034082P03AtanP1 = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a94ced9e85a5128b
  have hBridge3 : q11EdgeS002G034082P03AtanDown = N3.frac (124869203095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124869203095 : Int) * (124869203095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15592317881580357579025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P03AtanDown ^ 2) = (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) := pow_two q11EdgeS002G034082P03AtanDown
  have hBridge10 : (q11EdgeS002G034082P03AtanDown ^ 2) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15592317881580357579025 : Int) * (15592317881580357579025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (243120376920250569874947571011581759119950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P03AtanP1 * (q11EdgeS002G034082P03AtanDown ^ 2)) = N3.frac (243120376920250569874947571011581759119950625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (243120376920250569874947571011581759119950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (243120376920250569874947571011581759119950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P03AtanP1 * (q11EdgeS002G034082P03AtanDown ^ 2)) = q11EdgeS002G034082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P03AtanDown ^ 2) 1 q11EdgeS002G034082P03AtanP1 q11EdgeS002G034082P03AtanP2 q11EdgeS002G034082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b121aa2dbef9c4bb : q11EdgeS002G034082P03AtanP3 = N3.frac (3790810200430179425022667051650404690130526813983330884302535640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P03AtanP3_exact : (q11EdgeS002G034082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G034082P03AtanP3 = N3.frac (3790810200430179425022667051650404690130526813983330884302535640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b121aa2dbef9c4bb
  have hBridge2 : q11EdgeS002G034082P03AtanP2 = N3.frac (243120376920250569874947571011581759119950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_18fd4e42684154cd
  have hBridge3 : q11EdgeS002G034082P03AtanDown = N3.frac (124869203095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124869203095 : Int) * (124869203095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15592317881580357579025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P03AtanDown ^ 2) = (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) := pow_two q11EdgeS002G034082P03AtanDown
  have hBridge10 : (q11EdgeS002G034082P03AtanDown ^ 2) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (243120376920250569874947571011581759119950625 : Int) * (15592317881580357579025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3790810200430179425022667051650404690130526813983330884302535640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P03AtanP2 * (q11EdgeS002G034082P03AtanDown ^ 2)) = N3.frac (3790810200430179425022667051650404690130526813983330884302535640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3790810200430179425022667051650404690130526813983330884302535640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3790810200430179425022667051650404690130526813983330884302535640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P03AtanP2 * (q11EdgeS002G034082P03AtanDown ^ 2)) = q11EdgeS002G034082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P03AtanDown ^ 2) 2 q11EdgeS002G034082P03AtanP2 q11EdgeS002G034082P03AtanP3 q11EdgeS002G034082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_999f2dbdb28bd119 : q11EdgeS002G034082P03AtanP4 = N3.frac (59107517673844705971284164244410677166652940962247908836261181111676309475686902437890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P03AtanP4_exact : (q11EdgeS002G034082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G034082P03AtanP4 = N3.frac (59107517673844705971284164244410677166652940962247908836261181111676309475686902437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_999f2dbdb28bd119
  have hBridge2 : q11EdgeS002G034082P03AtanP3 = N3.frac (3790810200430179425022667051650404690130526813983330884302535640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b121aa2dbef9c4bb
  have hBridge3 : q11EdgeS002G034082P03AtanDown = N3.frac (124869203095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124869203095 : Int) * (124869203095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15592317881580357579025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P03AtanDown ^ 2) = (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) := pow_two q11EdgeS002G034082P03AtanDown
  have hBridge10 : (q11EdgeS002G034082P03AtanDown ^ 2) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3790810200430179425022667051650404690130526813983330884302535640625 : Int) * (15592317881580357579025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (59107517673844705971284164244410677166652940962247908836261181111676309475686902437890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P03AtanP3 * (q11EdgeS002G034082P03AtanDown ^ 2)) = N3.frac (59107517673844705971284164244410677166652940962247908836261181111676309475686902437890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59107517673844705971284164244410677166652940962247908836261181111676309475686902437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (59107517673844705971284164244410677166652940962247908836261181111676309475686902437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P03AtanP3 * (q11EdgeS002G034082P03AtanDown ^ 2)) = q11EdgeS002G034082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P03AtanDown ^ 2) 3 q11EdgeS002G034082P03AtanP3 q11EdgeS002G034082P03AtanP4 q11EdgeS002G034082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a33143674211264e : q11EdgeS002G034082P03AtanP5 = N3.frac (921623204761715830792611459801572894624127717275194962181739565727851422324402144766580801907521198552744140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P03AtanP5_exact : (q11EdgeS002G034082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G034082P03AtanP5 = N3.frac (921623204761715830792611459801572894624127717275194962181739565727851422324402144766580801907521198552744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a33143674211264e
  have hBridge2 : q11EdgeS002G034082P03AtanP4 = N3.frac (59107517673844705971284164244410677166652940962247908836261181111676309475686902437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_999f2dbdb28bd119
  have hBridge3 : q11EdgeS002G034082P03AtanDown = N3.frac (124869203095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124869203095 : Int) * (124869203095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15592317881580357579025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P03AtanDown ^ 2) = (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) := pow_two q11EdgeS002G034082P03AtanDown
  have hBridge10 : (q11EdgeS002G034082P03AtanDown ^ 2) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59107517673844705971284164244410677166652940962247908836261181111676309475686902437890625 : Int) * (15592317881580357579025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (921623204761715830792611459801572894624127717275194962181739565727851422324402144766580801907521198552744140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P03AtanP4 * (q11EdgeS002G034082P03AtanDown ^ 2)) = N3.frac (921623204761715830792611459801572894624127717275194962181739565727851422324402144766580801907521198552744140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (921623204761715830792611459801572894624127717275194962181739565727851422324402144766580801907521198552744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (921623204761715830792611459801572894624127717275194962181739565727851422324402144766580801907521198552744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P03AtanP4 * (q11EdgeS002G034082P03AtanDown ^ 2)) = q11EdgeS002G034082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P03AtanDown ^ 2) 4 q11EdgeS002G034082P03AtanP4 q11EdgeS002G034082P03AtanP5 q11EdgeS002G034082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1df23dd68a37c47b : q11EdgeS002G034082P03AtanP6 = N3.frac (14370241975685497104597177318913394290440627332108855205937688420320223318448928857953801275731212100502595890216102938848379150390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P03AtanP6_exact : (q11EdgeS002G034082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G034082P03AtanP6 = N3.frac (14370241975685497104597177318913394290440627332108855205937688420320223318448928857953801275731212100502595890216102938848379150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1df23dd68a37c47b
  have hBridge2 : q11EdgeS002G034082P03AtanP5 = N3.frac (921623204761715830792611459801572894624127717275194962181739565727851422324402144766580801907521198552744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a33143674211264e
  have hBridge3 : q11EdgeS002G034082P03AtanDown = N3.frac (124869203095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124869203095 : Int) * (124869203095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15592317881580357579025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P03AtanDown ^ 2) = (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanDown) := pow_two q11EdgeS002G034082P03AtanDown
  have hBridge10 : (q11EdgeS002G034082P03AtanDown ^ 2) = N3.frac (15592317881580357579025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (921623204761715830792611459801572894624127717275194962181739565727851422324402144766580801907521198552744140625 : Int) * (15592317881580357579025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14370241975685497104597177318913394290440627332108855205937688420320223318448928857953801275731212100502595890216102938848379150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P03AtanP5 * (q11EdgeS002G034082P03AtanDown ^ 2)) = N3.frac (14370241975685497104597177318913394290440627332108855205937688420320223318448928857953801275731212100502595890216102938848379150390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14370241975685497104597177318913394290440627332108855205937688420320223318448928857953801275731212100502595890216102938848379150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14370241975685497104597177318913394290440627332108855205937688420320223318448928857953801275731212100502595890216102938848379150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P03AtanP5 * (q11EdgeS002G034082P03AtanDown ^ 2)) = q11EdgeS002G034082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P03AtanDown ^ 2) 5 q11EdgeS002G034082P03AtanP5 q11EdgeS002G034082P03AtanP6 q11EdgeS002G034082P03AtanP5_exact hBridge19
def q11EdgeS002G034082P03AtanSeries : QI := ⟨((38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655 : Rat) / (99 * 2 ^ 520)), ((38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329 : Rat) / (99 * 2 ^ 520))⟩
def q11EdgeS002G034082P03AtanShifted : QI := ⟨((38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655 : Rat) / (99 * 2 ^ 520)), ((38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329 : Rat) / (99 * 2 ^ 520))⟩
def q11EdgeS002G034082P03AtanPositive : QI := ⟨((47239472655080733986087728726310110144953005841979404077948576796168168613150910410065882622035908596355849367025674743456419228295337404734189358463316937985743728455459127 : Rat) / (9441375732421875 * 2 ^ 520)), ((47239472655112813988929486202958578370230189796155088050382297480682784626107737684934972336005144399128350115826948287255563843821302047482647477921124204985714362153164489 : Rat) / (9441375732421875 * 2 ^ 520))⟩
def q11EdgeS002G034082P03AtanValue : QI := ⟨((1602772346887 : Rat) / 1099511627776), ((1602772346889 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bd5ac5bed912a3e5 : q11EdgeS002G034082P03AtanSeries.lo = N3.frac (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655) (((99 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7fa926d1de9bd3d : q11EdgeS002G034082P03AtanSeries.hi = N3.frac (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329) (((99 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P03AtanSeries_exact : atser q11EdgeS002G034082P03AtanRatio = q11EdgeS002G034082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G034082P03AtanRatio q11EdgeS002G034082P03AtanDown q11EdgeS002G034082P03AtanUp q11EdgeS002G034082P03AtanH0 q11EdgeS002G034082P03AtanP6 q11EdgeS002G034082P03AtanSeries
    q11EdgeS002G034082P03AtanDown_exact q11EdgeS002G034082P03AtanUp_exact q11EdgeS002G034082P03AtanH0_exact q11EdgeS002G034082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P03AtanDown = N3.frac (124869203095) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082P03AtanUp = N3.frac (15608650387) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G034082P03AtanH0 = N3.frac (254552100939976353878302361998646319333243894508673760681645796454057586422798577479992272882263527259992526969689607759399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_235577f4a548a965
  have hBridge7 : q11EdgeS002G034082P03AtanP6 = N3.frac (14370241975685497104597177318913394290440627332108855205937688420320223318448928857953801275731212100502595890216102938848379150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1df23dd68a37c47b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (124869203095 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124869203095 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G034082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (124869203095 : Int) * (254552100939976353878302361998646319333243894508673760681645796454057586422798577479992272882263527259992526969689607759399 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (31785717990532847736927328554227177363897056848572339061653854596274747595853950109626248421566025408739075718360436540419281626139905 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanH0) = N3.frac (31785717990532847736927328554227177363897056848572339061653854596274747595853950109626248421566025408739075718360436540419281626139905) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (124869203095 : Int) * (14370241975685497104597177318913394290440627332108855205937688420320223318448928857953801275731212100502595890216102938848379150390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1794400663786166389799979392799124216368844111372308655358181265271795690487154157949039617626550818408180197790106881310484621541690501708984375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanP6) = N3.frac (1794400663786166389799979392799124216368844111372308655358181265271795690487154157949039617626550818408180197790106881310484621541690501708984375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1794400663786166389799979392799124216368844111372308655358181265271795690487154157949039617626550818408180197790106881310484621541690501708984375 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (138030820291243568446152260984548016643757239336331435027552405020907360806704165996079970586657755262167707522315913946960355503206961669921875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanP6) / (13 : Rat)) = N3.frac (138030820291243568446152260984548016643757239336331435027552405020907360806704165996079970586657755262167707522315913946960355503206961669921875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : ((31785717990532847736927328554227177363897056848572339061653854596274747595853950109626248421566025408739075718360436540419281626139905 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (138030820291243568446152260984548016643757239336331435027552405020907360806704165996079970586657755262167707522315913946960355503206961669921875 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((99 * 2 ^ 520 : Nat) : Int) : Int) = (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanH0) - ((q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanP6) / (13 : Rat))) = N3.frac (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655) (((99 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt37 : ((31785717990532847736927328554227177363897056848572339061653854596274747595853950109626248421566025408739075718360436540419281626139905 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (138030820291243568446152260984548016643757239336331435027552405020907360806704165996079970586657755262167707522315913946960355503206961669921875 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((99 * 2 ^ 520 : Nat) : Int) : Int) = (38426575173758051863940455541275282911328638136631082621546302328185755108060011484662031208139326035604131576676978734209673198359805849816885729414765818905 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanH0) + ((q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanP6) / (13 : Rat))) = N3.frac (38426575173758051863940455541275282911328638136631082621546302328185755108060011484662031208139326035604131576676978734209673198359805849816885729414765818905) (((99 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15608650387 : Int) * 1099511627776 - (124869203095 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G034082P03AtanUp - q11EdgeS002G034082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt47 : ((38426575173758051863940455541275282911328638136631082621546302328185755108060011484662031208139326035604131576676978734209673198359805849816885729414765818905 : Int) * 1099511627776 + (1 : Int) * ((99 * 2 ^ 520 : Nat) : Int)) * (((99 * 2 ^ 520 : Nat) : Int) : Int) = (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329 : Int) * ((99 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanH0) + ((q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P03AtanUp - q11EdgeS002G034082P03AtanDown)) = N3.frac (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329) (((99 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G034082P03AtanSeries.lo = N3.frac (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd5ac5bed912a3e5
  have hBridge52 : q11EdgeS002G034082P03AtanSeries.hi = N3.frac (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7fa926d1de9bd3d
  have hInt53 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt54 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt55 : (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655 : Int) * ((99 * 2 ^ 520 : Nat) : Int) = (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655 : Int) * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanH0) - ((q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanP6) / (13 : Rat))) = q11EdgeS002G034082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt58 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt59 : (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329 : Int) * ((99 * 2 ^ 520 : Nat) : Int) = (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329 : Int) * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanH0) + ((q11EdgeS002G034082P03AtanDown * q11EdgeS002G034082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P03AtanUp - q11EdgeS002G034082P03AtanDown)) = q11EdgeS002G034082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d0dd8e5117b24805 : q11EdgeS002G034082P03AtanShifted.lo = N3.frac (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655) (((99 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b54e84d08a1f80db : q11EdgeS002G034082P03AtanShifted.hi = N3.frac (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329) (((99 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P03AtanShifted_exact : atanS q11EdgeS002G034082P03AtanReduced = q11EdgeS002G034082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G034082P03AtanReduced q11EdgeS002G034082P03AtanRatio q11EdgeS002G034082P03AtanIndex q11EdgeS002G034082P03AtanSeries q11EdgeS002G034082P03AtanShifted
    q11EdgeS002G034082P03AtanIndex_exact q11EdgeS002G034082P03AtanRatio_exact q11EdgeS002G034082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P03AtanSeries.lo = N3.frac (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd5ac5bed912a3e5
  have hBridge5 : q11EdgeS002G034082P03AtanSeries.hi = N3.frac (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7fa926d1de9bd3d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt8 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt9 : ((0 : Int) * ((99 * 2 ^ 520 : Nat) : Int) + (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655 : Int) * 1) * (((99 * 2 ^ 520 : Nat) : Int) : Int) = (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655 : Int) * 1 * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G034082P03AtanSeries.lo) = N3.frac (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655) (((99 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : ((0 : Int) * ((99 * 2 ^ 520 : Nat) : Int) + (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329 : Int) * 1) * (((99 * 2 ^ 520 : Nat) : Int) : Int) = (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329 : Int) * 1 * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G034082P03AtanSeries.hi) = N3.frac (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329) (((99 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G034082P03AtanShifted.lo = N3.frac (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0dd8e5117b24805
  have hBridge17 : q11EdgeS002G034082P03AtanShifted.hi = N3.frac (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b54e84d08a1f80db
  have hInt18 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655 : Int) * ((99 * 2 ^ 520 : Nat) : Int) = (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655 : Int) * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G034082P03AtanSeries.lo) = q11EdgeS002G034082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329 : Int) * ((99 * 2 ^ 520 : Nat) : Int) = (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329 : Int) * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G034082P03AtanSeries.hi) = q11EdgeS002G034082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G034082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_21a23d7ebcd792e6 : q11EdgeS002G034082P03AtanPositive.lo = N3.frac (47239472655080733986087728726310110144953005841979404077948576796168168613150910410065882622035908596355849367025674743456419228295337404734189358463316937985743728455459127) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7dfeb9e01421f1e0 : q11EdgeS002G034082P03AtanPositive.hi = N3.frac (47239472655112813988929486202958578370230189796155088050382297480682784626107737684934972336005144399128350115826948287255563843821302047482647477921124204985714362153164489) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P03AtanPositive_exact : atanP q11EdgeS002G034082P03AtanMagnitude = q11EdgeS002G034082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G034082P03AtanMagnitude q11EdgeS002G034082P03AtanReduced q11EdgeS002G034082P03AtanShifted q11EdgeS002G034082P03AtanPositive
    q11EdgeS002G034082P03AtanReduced_exact q11EdgeS002G034082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P03AtanMagnitude = N3.frac (46234126433651947253) (5250711659375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5250711659375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5250711659374999999 rfl
  have hInt7 : (1 : Int) * 5250711659375000000 < (46234126433651947253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40983414774276947252 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G034082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G034082P03AtanShifted.lo = N3.frac (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0dd8e5117b24805
  have hBridge24 : q11EdgeS002G034082P03AtanShifted.hi = N3.frac (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b54e84d08a1f80db
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt33 : ((157079632679489661923 : Int) * ((99 * 2 ^ 520 : Nat) : Int) - (38426575174067104970421738772182061037078161600900193837670134472120811647062923286805188004531236339807417281821801600390692454026455199409135269660088546329 : Int) * 100000000000000000000) * (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) = (47239472655080733986087728726310110144953005841979404077948576796168168613150910410065882622035908596355849367025674743456419228295337404734189358463316937985743728455459127 : Int) * 100000000000000000000 * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P03AtanShifted.hi) = N3.frac (47239472655080733986087728726310110144953005841979404077948576796168168613150910410065882622035908596355849367025674743456419228295337404734189358463316937985743728455459127) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt42 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt43 : ((314159265358979323847 : Int) * ((99 * 2 ^ 520 : Nat) : Int) - (38426575173730721761522789314722944763653697629335618688157708704050299731865871827222303783272102201427973341135069528120254647398307699427250751004121287655 : Int) * 200000000000000000000) * (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) = (47239472655112813988929486202958578370230189796155088050382297480682784626107737684934972336005144399128350115826948287255563843821302047482647477921124204985714362153164489 : Int) * 200000000000000000000 * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P03AtanShifted.lo) = N3.frac (47239472655112813988929486202958578370230189796155088050382297480682784626107737684934972336005144399128350115826948287255563843821302047482647477921124204985714362153164489) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G034082P03AtanPositive.lo = N3.frac (47239472655080733986087728726310110144953005841979404077948576796168168613150910410065882622035908596355849367025674743456419228295337404734189358463316937985743728455459127) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21a23d7ebcd792e6
  have hBridge46 : q11EdgeS002G034082P03AtanPositive.hi = N3.frac (47239472655112813988929486202958578370230189796155088050382297480682784626107737684934972336005144399128350115826948287255563843821302047482647477921124204985714362153164489) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7dfeb9e01421f1e0
  have hInt47 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt48 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt49 : (47239472655080733986087728726310110144953005841979404077948576796168168613150910410065882622035908596355849367025674743456419228295337404734189358463316937985743728455459127 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) = (47239472655080733986087728726310110144953005841979404077948576796168168613150910410065882622035908596355849367025674743456419228295337404734189358463316937985743728455459127 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P03AtanShifted.hi) = q11EdgeS002G034082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt52 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt53 : (47239472655112813988929486202958578370230189796155088050382297480682784626107737684934972336005144399128350115826948287255563843821302047482647477921124204985714362153164489 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) = (47239472655112813988929486202958578370230189796155088050382297480682784626107737684934972336005144399128350115826948287255563843821302047482647477921124204985714362153164489 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P03AtanShifted.lo) = q11EdgeS002G034082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G034082P03AtanValue_exact : atanI q11EdgeS002G034082P03AtanArgument = q11EdgeS002G034082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G034082P03AtanArgument q11EdgeS002G034082P03AtanMagnitude q11EdgeS002G034082P03AtanPositive q11EdgeS002G034082P03AtanValue
    q11EdgeS002G034082P03AtanMagnitude_exact q11EdgeS002G034082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P03AtanArgument = N3.frac (46234126433651947253) (5250711659375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5250711659375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5250711659374999999 rfl
  have hInt7 : (0 : Int) * 5250711659375000000 ≤ (46234126433651947253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46234126433651947253 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G034082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P03AtanPositive.lo = N3.frac (47239472655080733986087728726310110144953005841979404077948576796168168613150910410065882622035908596355849367025674743456419228295337404734189358463316937985743728455459127) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21a23d7ebcd792e6
  have hBridge10 : q11EdgeS002G034082P03AtanPositive.hi = N3.frac (47239472655112813988929486202958578370230189796155088050382297480682784626107737684934972336005144399128350115826948287255563843821302047482647477921124204985714362153164489) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7dfeb9e01421f1e0
  have hInt11 : 0 < ((9441375732421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt12 : (1602772346887 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) ≤ (47239472655080733986087728726310110144953005841979404077948576796168168613150910410065882622035908596355849367025674743456419228295337404734189358463316937985743728455459127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1585726058088643515863196506737452429851812959429989022379348525084882141544424275015741134903769765402516586195132678480070739011342100440996806959264756045195041205911552 rfl
  have hInt13 : (47239472655080733986087728726310110144953005841979404077948576796168168613150910410065882622035908596355849367025674743456419228295337404734189358463316937985743728455459127 : Int) * 1099511627776 < ((1602772346887 : Int)+1) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30820840960083160997267381491855779177092943296396352393505236019066842442861853818328632779122681390391261586667712024511180100792923290786955616175557643954804958794088447 rfl
  have hBridge14 : (rdn q11EdgeS002G034082P03AtanPositive.lo) = N3.frac (1602772346887) 1099511627776 := root129_rdn_cert (1602772346887 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9441375732421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt16 : ((1602772346889 : Int)-1) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) < (47239472655112813988929486202958578370230189796155088050382297480682784626107737684934972336005144399128350115826948287255563843821302047482647477921124204985714362153164489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4451495183516307897108225819674619072001533512357789709281172850689421360925154895364070714047710734275893297773815388867886640186578148430571074644001957207455529869246463 rfl
  have hInt17 : (47239472655112813988929486202958578370230189796155088050382297480682784626107737684934972336005144399128350115826948287255563843821302047482647477921124204985714362153164489 : Int) * 1099511627776 ≤ (1602772346889 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27955071834655496616022352178918612534943222743468551706603411693462303223481123197980303199978740421517884875089029314123364199617687242797381348490820442792544470130753536 rfl
  have hBridge18 : (rup q11EdgeS002G034082P03AtanPositive.hi) = N3.frac (1602772346889) 1099511627776 := root129_rup_cert (1602772346889 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G034082P03AtanValue.lo = N3.frac (1602772346887) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G034082P03AtanValue.hi = N3.frac (1602772346889) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1602772346887 : Int) * 1099511627776 = (1602772346887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G034082P03AtanPositive.lo) = q11EdgeS002G034082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1602772346889 : Int) * 1099511627776 = (1602772346889 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G034082P03AtanPositive.hi) = q11EdgeS002G034082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G034082P03 : EV := ⟨⟨((-253506066569 : Rat) / 549755813888), ((-507012133131 : Rat) / 1099511627776)⟩, ⟨((1259392965991 : Rat) / 2199023255552), ((629696482999 : Rat) / 1099511627776)⟩, ⟨((1602772346887 : Rat) / 1099511627776), ((1602772346889 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G034082P03AtU_exact : edge q11EdgeS002G034082P03U q11EdgeS002G034082Y = q11EdgeS002G034082P03 := by
  refine q11Edge082_exact q11EdgeS002G034082P03U q11EdgeS002G034082Y q11EdgeS002G034082P03LogArgument q11EdgeS002G034082P03AtanArgument q11EdgeS002G034082P03LogValue q11EdgeS002G034082P03AtanValue q11EdgeS002G034082P03
    q11EdgeS002G034082P03LogArgument_exact q11EdgeS002G034082P03AtanArgument_exact q11EdgeS002G034082P03LogValue_exact q11EdgeS002G034082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P03U = N3.frac (138702379300955841759) (78730644606610111250) := rfl
  have hBridge5 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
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
  have hInt17 : 0 < (78730644606610111250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78730644606610111249 rfl
  have hInt18 : (0 : Int) * 78730644606610111250 ≤ (138702379300955841759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138702379300955841759 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G034082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62984515685288089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984515685288088 rfl
  have hInt22 : (0 : Int) * 62984515685288089 ≤ (12601707982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12601707982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G034082P03LogValue.lo = N3.frac (1259392965991) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G034082P03LogValue.hi = N3.frac (629696482999) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1259392965991 : Int) * (2199023255552 : Int) = (1259392965991 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P03LogValue.lo) = N3.frac (1259392965991) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (629696482999 : Int) * (1099511627776 : Int) = (629696482999 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P03LogValue.hi) = N3.frac (629696482999) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G034082P03AtanValue.lo = N3.frac (1602772346887) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G034082P03AtanValue.hi = N3.frac (1602772346889) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1259392965991 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-939630289561 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P03LogValue.lo) - (1 : Rat)) = N3.frac (-939630289561) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78730644606610111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (173130518414535277179735900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (138702379300955841759 : Int) * (-939630289561 : Int) * (173130518414535277179735900160000 : Int) = (-130328956825356790356083665577799 : Int) * 78730644606610111250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P03LogValue.lo) - (1 : Rat))) = N3.frac (-130328956825356790356083665577799) (173130518414535277179735900160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12601707982500000 : Int) * (1602772346887 : Int) * (2164131480181690964746698752 : Int) = (631177158684255216421171875 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G034082Y * q11EdgeS002G034082P03AtanValue.lo) = N3.frac (631177158684255216421171875) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (173130518414535277179735900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (173130518414535277179735900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-130328956825356790356083665577799 : Int) * 2164131480181690964746698752 + (631177158684255216421171875 : Int) * 173130518414535277179735900160000) * (173130518414535277179735900160000 : Int) = (-79834784130616373042389915577799 : Int) * 173130518414535277179735900160000 * 2164131480181690964746698752 := rfl
  have hBridge57 : ((q11EdgeS002G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P03AtanValue.lo)) = N3.frac (-79834784130616373042389915577799) (173130518414535277179735900160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((629696482999 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-469815144777 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P03LogValue.hi) - (1 : Rat)) = N3.frac (-469815144777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78730644606610111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86565259207267638589867950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (138702379300955841759 : Int) * (-469815144777 : Int) * (86565259207267638589867950080000 : Int) = (-65164478412192936850488487342743 : Int) * 78730644606610111250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P03LogValue.hi) - (1 : Rat))) = N3.frac (-65164478412192936850488487342743) (86565259207267638589867950080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12601707982500000 : Int) * (1602772346889 : Int) * (2164131480181690964746698752 : Int) = (631177158685042823170078125 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G034082Y * q11EdgeS002G034082P03AtanValue.hi) = N3.frac (631177158685042823170078125) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86565259207267638589867950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86565259207267638589867950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-65164478412192936850488487342743 : Int) * 2164131480181690964746698752 + (631177158685042823170078125 : Int) * 86565259207267638589867950080000) * (86565259207267638589867950080000 : Int) = (-39917392064791223923685362342743 : Int) * 86565259207267638589867950080000 * 2164131480181690964746698752 := rfl
  have hBridge77 : ((q11EdgeS002G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P03AtanValue.hi)) = N3.frac (-39917392064791223923685362342743) (86565259207267638589867950080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (173130518414535277179735900160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-507012133138 : Int) * 173130518414535277179735900160000 ≤ (-79834784130616373042389915577799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41739305814609841367197444734976 rfl
  have hInt80 : (-79834784130616373042389915577799 : Int) * 1099511627776 < ((-507012133138 : Int)+1) * 173130518414535277179735900160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131391212599925435812538455425023 rfl
  have hBridge81 : (rdn ((q11EdgeS002G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P03AtanValue.lo))) = N3.frac (-507012133138) 1099511627776 := root129_rdn_cert (-507012133138 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86565259207267638589867950080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-507012133131 : Int)-1) * 86565259207267638589867950080000 < (-39917392064791223923685362342743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69884484750783501927161299730431 rfl
  have hInt84 : (-39917392064791223923685362342743 : Int) * 1099511627776 ≤ (-507012133131 : Int) * 86565259207267638589867950080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16680774456484136662706650349568 rfl
  have hBridge85 : (rup ((q11EdgeS002G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P03AtanValue.hi))) = N3.frac (-507012133131) 1099511627776 := root129_rup_cert (-507012133131 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G034082P03.g.lo = N3.frac (-253506066569) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-507012133138 : Int) * 549755813888 = (-253506066569 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P03AtanValue.lo))) = q11EdgeS002G034082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G034082P03.g.hi = N3.frac (-507012133131) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-507012133131 : Int) * 1099511627776 = (-507012133131 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P03AtanValue.hi))) = q11EdgeS002G034082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G034082P03.l.lo = N3.frac (1259392965991) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1259392965991 : Int) * 2199023255552 = (1259392965991 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P03LogValue.lo) = q11EdgeS002G034082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G034082P03.l.hi = N3.frac (629696482999) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (629696482999 : Int) * 1099511627776 = (629696482999 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P03LogValue.hi) = q11EdgeS002G034082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G034082P03.a.lo = N3.frac (1602772346887) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1602772346887 : Int) * 1099511627776 = (1602772346887 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G034082P03AtanValue.lo = q11EdgeS002G034082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G034082P03.a.hi = N3.frac (1602772346889) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1602772346889 : Int) * 1099511627776 = (1602772346889 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G034082P03AtanValue.hi = q11EdgeS002G034082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G034082P03_exact : edge (q11EdgeS002G034082X - pinnedEdge 3) q11EdgeS002G034082Y = q11EdgeS002G034082P03 := by
  rw [q11EdgeS002G034082P03U_exact]
  exact q11EdgeS002G034082P03AtU_exact

end Li2Lean.P0.Q11Data
end
