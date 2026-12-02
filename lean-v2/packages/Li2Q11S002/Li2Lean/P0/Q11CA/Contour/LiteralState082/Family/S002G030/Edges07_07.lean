/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G030.Coordinates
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
def q11EdgeS002G030082P07U : Rat := ((49695165128677423307 : Rat) / 39344434105491355625)
def q11EdgeS002G030082P07LogArgument : Rat := ((2527362977893361037006804485178866816249 : Rat) / 1547984495081351369045108611600219140625)
def q11EdgeS002G030082P07AtanArgument : Rat := ((49695165128677423307 : Rat) / 7599575035937500000)
theorem q11EdgeS002G030082P07U_exact : q11EdgeS002G030082X - pinnedEdge 7 = q11EdgeS002G030082P07U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39344434105491355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751661227978841587081 : Int) * 32 - (36 : Int) * 314755472843930845000) * (39344434105491355625 : Int) = (49695165128677423307 : Int) * 314755472843930845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G030082X - pinnedEdge 7) = N3.frac (49695165128677423307) (39344434105491355625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082P07U = N3.frac (49695165128677423307) (39344434105491355625) := rfl
  have hInt9 : (39344434105491355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39344434105491355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49695165128677423307 : Int) * 39344434105491355625 = (49695165128677423307 : Int) * 39344434105491355625 := rfl
  have hBridge12 : (q11EdgeS002G030082X - pinnedEdge 7) = q11EdgeS002G030082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G030082P07LogArgument_exact : q11EdgeS002G030082P07U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082P07LogArgument := by
  have hBridge1 : q11EdgeS002G030082P07U = N3.frac (49695165128677423307) (39344434105491355625) := rfl
  have hInt2 : (39344434105491355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39344434105491355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547984495081351369045108611600219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49695165128677423307 : Int) * (49695165128677423307 : Int) * (1547984495081351369045108611600219140625 : Int) = (2469609437166516582590300578928866816249 : Int) * 39344434105491355625 * 39344434105491355625 := rfl
  have hBridge6 : (q11EdgeS002G030082P07U * q11EdgeS002G030082P07U) = N3.frac (2469609437166516582590300578928866816249) (1547984495081351369045108611600219140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P07U ^ 2) = (q11EdgeS002G030082P07U * q11EdgeS002G030082P07U) := pow_two q11EdgeS002G030082P07U
  have hBridge8 : (q11EdgeS002G030082P07U ^ 2) = N3.frac (2469609437166516582590300578928866816249) (1547984495081351369045108611600219140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt10 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12159320057500000 : Int) * (12159320057500000 : Int) * (3962840307408259504755478045696561 : Int) = (147849064260721803306250000000000 : Int) * 62951094568786169 * 62951094568786169 := rfl
  have hBridge14 : (q11EdgeS002G030082Y * q11EdgeS002G030082Y) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G030082Y ^ 2) = (q11EdgeS002G030082Y * q11EdgeS002G030082Y) := pow_two q11EdgeS002G030082Y
  have hBridge16 : (q11EdgeS002G030082Y ^ 2) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := hBridge15.trans hBridge14
  have hInt17 : (1547984495081351369045108611600219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1547984495081351369045108611600219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2469609437166516582590300578928866816249 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 1547984495081351369045108611600219140625) * (1547984495081351369045108611600219140625 : Int) = (2527362977893361037006804485178866816249 : Int) * 1547984495081351369045108611600219140625 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082P07U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (2527362977893361037006804485178866816249) (1547984495081351369045108611600219140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082P07LogArgument = N3.frac (2527362977893361037006804485178866816249) (1547984495081351369045108611600219140625) := rfl
  have hInt23 : (1547984495081351369045108611600219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1547984495081351369045108611600219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2527362977893361037006804485178866816249 : Int) * 1547984495081351369045108611600219140625 = (2527362977893361037006804485178866816249 : Int) * 1547984495081351369045108611600219140625 := rfl
  have hBridge26 : ((q11EdgeS002G030082P07U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082P07AtanArgument_exact : q11EdgeS002G030082P07U / q11EdgeS002G030082Y = q11EdgeS002G030082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G030082P07U = N3.frac (49695165128677423307) (39344434105491355625) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (39344434105491355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7599575035937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49695165128677423307 : Int) * 62951094568786169 * (7599575035937500000 : Int) = (49695165128677423307 : Int) * 39344434105491355625 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082P07U / q11EdgeS002G030082Y) = N3.frac (49695165128677423307) (7599575035937500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082P07AtanArgument = N3.frac (49695165128677423307) (7599575035937500000) := rfl
  have hInt10 : (7599575035937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7599575035937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49695165128677423307 : Int) * 7599575035937500000 = (49695165128677423307 : Int) * 7599575035937500000 := rfl
  have hBridge13 : (q11EdgeS002G030082P07U / q11EdgeS002G030082Y) = q11EdgeS002G030082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082P07LogK : Int := 1
def q11EdgeS002G030082P07LogDown : Rat := ((897575198793 : Rat) / 1099511627776)
def q11EdgeS002G030082P07LogUp : Rat := ((448787599397 : Rat) / 549755813888)
def q11EdgeS002G030082P07LogY : Rat := ((-201936428983 : Rat) / 1997086826569)
theorem q11EdgeS002G030082P07LogK_exact : logRed q11EdgeS002G030082P07LogArgument = q11EdgeS002G030082P07LogK := by
  have hBridge1 : q11EdgeS002G030082P07LogArgument = N3.frac (2527362977893361037006804485178866816249) (1547984495081351369045108611600219140625) := rfl
  have hInt2 : (1547984495081351369045108611600219140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (629660840360242336178937996161777714999 : Int) * 2527362977893361037006804485178866816249 + (-1028034519474994010794996024594108566174 : Int) * 1547984495081351369045108611600219140625 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082P07LogArgument.num = (2527362977893361037006804485178866816249 : Int) ∧ q11EdgeS002G030082P07LogArgument.den = (1547984495081351369045108611600219140625 : Nat) := N3.canonical hInt2 (629660840360242336178937996161777714999) (-1028034519474994010794996024594108566174) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2527362977893361037006804485178866816249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2527362977893361037006804485178866816249 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2527362977893361037006804485178866816249 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1547984495081351369045108611600219140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1547984495081351369045108611600219140625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1547984495081351369045108611600219140625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1547984495081351369045108611600219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1547984495081351369045108611600219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2527362977893361037006804485178866816249 : Int) * 1 * (1547984495081351369045108611600219140625 : Int) = (2527362977893361037006804485178866816249 : Int) * 1547984495081351369045108611600219140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G030082P07LogArgument / pow2z (0 : Int)) = N3.frac (2527362977893361037006804485178866816249) (1547984495081351369045108611600219140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1547984495081351369045108611600219140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1547984495081351369045108611600219140624 rfl
  have hInt41 : (4 : Int) * 1547984495081351369045108611600219140625 < (2527362977893361037006804485178866816249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390150953354677634839979009135723886246 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G030082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G030082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2527362977893361037006804485178866816249 : Int) - (Nat.log2 1547984495081351369045108611600219140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G030082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G030082P07LogDown_exact : rdn (q11EdgeS002G030082P07LogArgument / pow2z q11EdgeS002G030082P07LogK) = q11EdgeS002G030082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G030082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P07LogArgument = N3.frac (2527362977893361037006804485178866816249) (1547984495081351369045108611600219140625) := rfl
  have hInt10 : (1547984495081351369045108611600219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3095968990162702738090217223200438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2527362977893361037006804485178866816249 : Int) * 1 * (3095968990162702738090217223200438281250 : Int) = (2527362977893361037006804485178866816249 : Int) * 1547984495081351369045108611600219140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P07LogArgument / pow2z q11EdgeS002G030082P07LogK) = N3.frac (2527362977893361037006804485178866816249) (3095968990162702738090217223200438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3095968990162702738090217223200438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (897575198793 : Int) * 3095968990162702738090217223200438281250 ≤ (2527362977893361037006804485178866816249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2076725587514837004507677671352682000974 rfl
  have hInt18 : (2527362977893361037006804485178866816249 : Int) * 1099511627776 < ((897575198793 : Int)+1) * 3095968990162702738090217223200438281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019243402647865733582539551847756280275 rfl
  have hBridge19 : (rdn (q11EdgeS002G030082P07LogArgument / pow2z q11EdgeS002G030082P07LogK)) = N3.frac (897575198793) 1099511627776 := root129_rdn_cert (897575198793 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P07LogDown = N3.frac (897575198793) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897575198793 : Int) * 1099511627776 = (897575198793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G030082P07LogArgument / pow2z q11EdgeS002G030082P07LogK)) = q11EdgeS002G030082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P07LogUp_exact : rup (q11EdgeS002G030082P07LogArgument / pow2z q11EdgeS002G030082P07LogK) = q11EdgeS002G030082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G030082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P07LogArgument = N3.frac (2527362977893361037006804485178866816249) (1547984495081351369045108611600219140625) := rfl
  have hInt10 : (1547984495081351369045108611600219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3095968990162702738090217223200438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2527362977893361037006804485178866816249 : Int) * 1 * (3095968990162702738090217223200438281250 : Int) = (2527362977893361037006804485178866816249 : Int) * 1547984495081351369045108611600219140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P07LogArgument / pow2z q11EdgeS002G030082P07LogK) = N3.frac (2527362977893361037006804485178866816249) (3095968990162702738090217223200438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3095968990162702738090217223200438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((897575198794 : Int)-1) * 3095968990162702738090217223200438281250 < (2527362977893361037006804485178866816249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2076725587514837004507677671352682000973 rfl
  have hInt18 : (2527362977893361037006804485178866816249 : Int) * 1099511627776 ≤ (897575198794 : Int) * 3095968990162702738090217223200438281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1019243402647865733582539551847756280276 rfl
  have hBridge19 : (rup (q11EdgeS002G030082P07LogArgument / pow2z q11EdgeS002G030082P07LogK)) = N3.frac (897575198794) 1099511627776 := root129_rup_cert (897575198794 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P07LogUp = N3.frac (448787599397) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897575198794 : Int) * 549755813888 = (448787599397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G030082P07LogArgument / pow2z q11EdgeS002G030082P07LogK)) = q11EdgeS002G030082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P07LogY_exact : logCoordinate q11EdgeS002G030082P07LogDown = q11EdgeS002G030082P07LogY := by
  have hBridge1 : q11EdgeS002G030082P07LogDown = N3.frac (897575198793) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((897575198793 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-201936428983 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082P07LogDown - (1 : Rat)) = N3.frac (-201936428983) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((897575198793 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1997086826569 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082P07LogDown + (1 : Rat)) = N3.frac (1997086826569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-201936428983 : Int) * 1099511627776 * (1997086826569 : Int) = (-201936428983 : Int) * 1099511627776 * (1997086826569 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082P07LogDown - (1 : Rat)) / (q11EdgeS002G030082P07LogDown + (1 : Rat))) = N3.frac (-201936428983) (1997086826569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082P07LogDown = ((q11EdgeS002G030082P07LogDown - (1 : Rat)) / (q11EdgeS002G030082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082P07LogDown = N3.frac (-201936428983) (1997086826569) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082P07LogY = N3.frac (-201936428983) (1997086826569) := rfl
  have hInt23 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-201936428983 : Int) * 1997086826569 = (-201936428983 : Int) * 1997086826569 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082P07LogDown = q11EdgeS002G030082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082P07LogH0 : Rat := ((3508806612930666496824537184183238950609481594130750716106799249839909971702739090148589177108866846551413211470175032134928428 : Rat) / 3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465)
def q11EdgeS002G030082P07LogH1 : Rat := ((294058095252722201034339597926108891307063884232670309045967966436260199664614038948188929548641730467 : Rat) / 876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065)
def q11EdgeS002G030082P07LogH2 : Rat := ((44289454983190826938532887925768300949376029257371340394532281407600149242208 : Rat) / 219828967727887100606553672200727148749435555875295960991690372441249268140665)
def q11EdgeS002G030082P07LogH3 : Rat := ((1587419132985878781401169227046291538617000006624335 : Rat) / 11023538477769651915751652595533544724229312744336853)
def q11EdgeS002G030082P07LogH4 : Rat := ((44238918613563485749157972 : Rat) / 394847223492688469346864339)
def q11EdgeS002G030082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P07LogP1 : Rat := ((40778321350406202414289 : Rat) / 3988355792855439084311761)
def q11EdgeS002G030082P07LogP2 : Rat := ((1662871492156994327666210347941674212391375521 : Rat) / 15906981930403538117967752663107568144631042921121)
def q11EdgeS002G030082P07LogP3 : Rat := ((67809108071607381758466444129176595080164885750691742646791815219569 : Rat) / 63442703528971746206797596594726449855536956962567376909578751065295604081)
def q11EdgeS002G030082P07LogP4 : Rat := ((2765141599428428847788343377454587272949257185234939402530509027588348988820703702438021441 : Rat) / 253032074134184672001321342882175884110500124578671304413183588522817658358462863907144924627896641)
def q11EdgeS002G030082P07LogP5 : Rat := ((112757832720868655074262077770421184425938769505036875094197713175058218545064710177658878494166310714722546770449 : Rat) / 1009181938651302347572942770905142484827416341288731673778154022367394602898803154987619782259312469203187024270634528694801)
def q11EdgeS002G030082P07LogP6 : Rat := ((4598075137466929371641779170965356229944008981686181390879237736496888086176389600240326016135617025223110644510382433421089103680545761 : Rat) / 4024976631065004059789581288814770570255903234484768774737899266692182987874612179800324271260961000762633633170927830669111927836481574302703854561)
theorem q11EdgeS002G030082P07LogH6_exact : hsum (q11EdgeS002G030082P07LogY ^ 2) 6 0 = q11EdgeS002G030082P07LogH6 := by
  have hBridge1 : q11EdgeS002G030082P07LogY = N3.frac (-201936428983) (1997086826569) := rfl
  have hInt2 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201936428983 : Int) * (-201936428983 : Int) * (3988355792855439084311761 : Int) = (40778321350406202414289 : Int) * 1997086826569 * 1997086826569 := rfl
  have hBridge6 : (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) = N3.frac (40778321350406202414289) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P07LogY ^ 2) = (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) := pow_two q11EdgeS002G030082P07LogY
  have hBridge8 : (q11EdgeS002G030082P07LogY ^ 2) = N3.frac (40778321350406202414289) (3988355792855439084311761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082P07LogH5_exact : hsum (q11EdgeS002G030082P07LogY ^ 2) 5 1 = q11EdgeS002G030082P07LogH5 := by
  have hBridge1 : q11EdgeS002G030082P07LogY = N3.frac (-201936428983) (1997086826569) := rfl
  have hInt2 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201936428983 : Int) * (-201936428983 : Int) * (3988355792855439084311761 : Int) = (40778321350406202414289 : Int) * 1997086826569 * 1997086826569 := rfl
  have hBridge6 : (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) = N3.frac (40778321350406202414289) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P07LogY ^ 2) = (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) := pow_two q11EdgeS002G030082P07LogY
  have hBridge8 : (q11EdgeS002G030082P07LogY ^ 2) = N3.frac (40778321350406202414289) (3988355792855439084311761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40778321350406202414289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3988355792855439084311761 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH6)) = q11EdgeS002G030082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P07LogY ^ 2) 5 0 q11EdgeS002G030082P07LogH6 q11EdgeS002G030082P07LogH5 q11EdgeS002G030082P07LogH6_exact hBridge32
theorem q11EdgeS002G030082P07LogH4_exact : hsum (q11EdgeS002G030082P07LogY ^ 2) 4 2 = q11EdgeS002G030082P07LogH4 := by
  have hBridge1 : q11EdgeS002G030082P07LogY = N3.frac (-201936428983) (1997086826569) := rfl
  have hInt2 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201936428983 : Int) * (-201936428983 : Int) * (3988355792855439084311761 : Int) = (40778321350406202414289 : Int) * 1997086826569 * 1997086826569 := rfl
  have hBridge6 : (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) = N3.frac (40778321350406202414289) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P07LogY ^ 2) = (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) := pow_two q11EdgeS002G030082P07LogY
  have hBridge8 : (q11EdgeS002G030082P07LogY ^ 2) = N3.frac (40778321350406202414289) (3988355792855439084311761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P07LogH4 = N3.frac (44238918613563485749157972) (394847223492688469346864339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43871913721409829927429371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40778321350406202414289 : Int) * (1 : Int) * (43871913721409829927429371 : Int) = (40778321350406202414289 : Int) * 3988355792855439084311761 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH5) = N3.frac (40778321350406202414289) (43871913721409829927429371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43871913721409829927429371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (394847223492688469346864339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43871913721409829927429371 + (40778321350406202414289 : Int) * 9) * (394847223492688469346864339 : Int) = (44238918613563485749157972 : Int) * 9 * 43871913721409829927429371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH5)) = N3.frac (44238918613563485749157972) (394847223492688469346864339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (394847223492688469346864339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (394847223492688469346864339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44238918613563485749157972 : Int) * 394847223492688469346864339 = (44238918613563485749157972 : Int) * 394847223492688469346864339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH5)) = q11EdgeS002G030082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P07LogY ^ 2) 4 1 q11EdgeS002G030082P07LogH5 q11EdgeS002G030082P07LogH4 q11EdgeS002G030082P07LogH5_exact hBridge32
theorem q11EdgeS002G030082P07LogH3_exact : hsum (q11EdgeS002G030082P07LogY ^ 2) 3 3 = q11EdgeS002G030082P07LogH3 := by
  have hBridge1 : q11EdgeS002G030082P07LogY = N3.frac (-201936428983) (1997086826569) := rfl
  have hInt2 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201936428983 : Int) * (-201936428983 : Int) * (3988355792855439084311761 : Int) = (40778321350406202414289 : Int) * 1997086826569 * 1997086826569 := rfl
  have hBridge6 : (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) = N3.frac (40778321350406202414289) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P07LogY ^ 2) = (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) := pow_two q11EdgeS002G030082P07LogY
  have hBridge8 : (q11EdgeS002G030082P07LogY ^ 2) = N3.frac (40778321350406202414289) (3988355792855439084311761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P07LogH3 = N3.frac (1587419132985878781401169227046291538617000006624335) (11023538477769651915751652595533544724229312744336853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P07LogH4 = N3.frac (44238918613563485749157972) (394847223492688469346864339) := rfl
  have hInt19 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (394847223492688469346864339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1574791211109950273678807513647649246318473249190979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40778321350406202414289 : Int) * (44238918613563485749157972 : Int) * (1574791211109950273678807513647649246318473249190979 : Int) = (1803988839418358246051673342663184614075251061908 : Int) * 3988355792855439084311761 * 394847223492688469346864339 := rfl
  have hBridge23 : ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH4) = N3.frac (1803988839418358246051673342663184614075251061908) (1574791211109950273678807513647649246318473249190979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1574791211109950273678807513647649246318473249190979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11023538477769651915751652595533544724229312744336853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1574791211109950273678807513647649246318473249190979 + (1803988839418358246051673342663184614075251061908 : Int) * 7) * (11023538477769651915751652595533544724229312744336853 : Int) = (1587419132985878781401169227046291538617000006624335 : Int) * 7 * 1574791211109950273678807513647649246318473249190979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH4)) = N3.frac (1587419132985878781401169227046291538617000006624335) (11023538477769651915751652595533544724229312744336853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11023538477769651915751652595533544724229312744336853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11023538477769651915751652595533544724229312744336853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1587419132985878781401169227046291538617000006624335 : Int) * 11023538477769651915751652595533544724229312744336853 = (1587419132985878781401169227046291538617000006624335 : Int) * 11023538477769651915751652595533544724229312744336853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH4)) = q11EdgeS002G030082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P07LogY ^ 2) 3 2 q11EdgeS002G030082P07LogH4 q11EdgeS002G030082P07LogH3 q11EdgeS002G030082P07LogH4_exact hBridge32
theorem q11EdgeS002G030082P07LogH2_exact : hsum (q11EdgeS002G030082P07LogY ^ 2) 2 4 = q11EdgeS002G030082P07LogH2 := by
  have hBridge1 : q11EdgeS002G030082P07LogY = N3.frac (-201936428983) (1997086826569) := rfl
  have hInt2 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201936428983 : Int) * (-201936428983 : Int) * (3988355792855439084311761 : Int) = (40778321350406202414289 : Int) * 1997086826569 * 1997086826569 := rfl
  have hBridge6 : (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) = N3.frac (40778321350406202414289) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P07LogY ^ 2) = (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) := pow_two q11EdgeS002G030082P07LogY
  have hBridge8 : (q11EdgeS002G030082P07LogY ^ 2) = N3.frac (40778321350406202414289) (3988355792855439084311761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P07LogH2 = N3.frac (44289454983190826938532887925768300949376029257371340394532281407600149242208) (219828967727887100606553672200727148749435555875295960991690372441249268140665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P07LogH3 = N3.frac (1587419132985878781401169227046291538617000006624335) (11023538477769651915751652595533544724229312744336853) := rfl
  have hInt19 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11023538477769651915751652595533544724229312744336853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43965793545577420121310734440145429749887111175059192198338074488249853628133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40778321350406202414289 : Int) * (1587419132985878781401169227046291538617000006624335 : Int) * (43965793545577420121310734440145429749887111175059192198338074488249853628133 : Int) = (64732287522681363444430697124574239897783616462429639238841383870059122815 : Int) * 3988355792855439084311761 * 11023538477769651915751652595533544724229312744336853 := rfl
  have hBridge23 : ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH3) = N3.frac (64732287522681363444430697124574239897783616462429639238841383870059122815) (43965793545577420121310734440145429749887111175059192198338074488249853628133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43965793545577420121310734440145429749887111175059192198338074488249853628133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (219828967727887100606553672200727148749435555875295960991690372441249268140665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43965793545577420121310734440145429749887111175059192198338074488249853628133 + (64732287522681363444430697124574239897783616462429639238841383870059122815 : Int) * 5) * (219828967727887100606553672200727148749435555875295960991690372441249268140665 : Int) = (44289454983190826938532887925768300949376029257371340394532281407600149242208 : Int) * 5 * 43965793545577420121310734440145429749887111175059192198338074488249853628133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH3)) = N3.frac (44289454983190826938532887925768300949376029257371340394532281407600149242208) (219828967727887100606553672200727148749435555875295960991690372441249268140665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (219828967727887100606553672200727148749435555875295960991690372441249268140665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (219828967727887100606553672200727148749435555875295960991690372441249268140665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44289454983190826938532887925768300949376029257371340394532281407600149242208 : Int) * 219828967727887100606553672200727148749435555875295960991690372441249268140665 = (44289454983190826938532887925768300949376029257371340394532281407600149242208 : Int) * 219828967727887100606553672200727148749435555875295960991690372441249268140665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH3)) = q11EdgeS002G030082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P07LogY ^ 2) 2 3 q11EdgeS002G030082P07LogH3 q11EdgeS002G030082P07LogH2 q11EdgeS002G030082P07LogH3_exact hBridge32
theorem q11EdgeS002G030082P07LogH1_exact : hsum (q11EdgeS002G030082P07LogY ^ 2) 1 5 = q11EdgeS002G030082P07LogH1 := by
  have hBridge1 : q11EdgeS002G030082P07LogY = N3.frac (-201936428983) (1997086826569) := rfl
  have hInt2 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201936428983 : Int) * (-201936428983 : Int) * (3988355792855439084311761 : Int) = (40778321350406202414289 : Int) * 1997086826569 * 1997086826569 := rfl
  have hBridge6 : (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) = N3.frac (40778321350406202414289) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P07LogY ^ 2) = (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) := pow_two q11EdgeS002G030082P07LogY
  have hBridge8 : (q11EdgeS002G030082P07LogY ^ 2) = N3.frac (40778321350406202414289) (3988355792855439084311761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P07LogH1 = N3.frac (294058095252722201034339597926108891307063884232670309045967966436260199664614038948188929548641730467) (876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P07LogH2 = N3.frac (44289454983190826938532887925768300949376029257371340394532281407600149242208) (219828967727887100606553672200727148749435555875295960991690372441249268140665) := rfl
  have hInt19 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (219828967727887100606553672200727148749435555875295960991690372441249268140665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40778321350406202414289 : Int) * (44289454983190826938532887925768300949376029257371340394532281407600149242208 : Int) * (876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065 : Int) = (1806049627738904872813446897195745159436240344304952448740921692405804260589431135436541603421110112 : Int) * 3988355792855439084311761 * 219828967727887100606553672200727148749435555875295960991690372441249268140665 := rfl
  have hBridge23 : ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH2) = N3.frac (1806049627738904872813446897195745159436240344304952448740921692405804260589431135436541603421110112) (876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065 + (1806049627738904872813446897195745159436240344304952448740921692405804260589431135436541603421110112 : Int) * 3) * (876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065 : Int) = (294058095252722201034339597926108891307063884232670309045967966436260199664614038948188929548641730467 : Int) * 3 * 876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH2)) = N3.frac (294058095252722201034339597926108891307063884232670309045967966436260199664614038948188929548641730467) (876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (294058095252722201034339597926108891307063884232670309045967966436260199664614038948188929548641730467 : Int) * 876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065 = (294058095252722201034339597926108891307063884232670309045967966436260199664614038948188929548641730467 : Int) * 876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH2)) = q11EdgeS002G030082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P07LogY ^ 2) 1 4 q11EdgeS002G030082P07LogH2 q11EdgeS002G030082P07LogH1 q11EdgeS002G030082P07LogH2_exact hBridge32
theorem q11EdgeS002G030082P07LogH0_exact : hsum (q11EdgeS002G030082P07LogY ^ 2) 0 6 = q11EdgeS002G030082P07LogH0 := by
  have hBridge1 : q11EdgeS002G030082P07LogY = N3.frac (-201936428983) (1997086826569) := rfl
  have hInt2 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201936428983 : Int) * (-201936428983 : Int) * (3988355792855439084311761 : Int) = (40778321350406202414289 : Int) * 1997086826569 * 1997086826569 := rfl
  have hBridge6 : (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) = N3.frac (40778321350406202414289) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P07LogY ^ 2) = (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) := pow_two q11EdgeS002G030082P07LogY
  have hBridge8 : (q11EdgeS002G030082P07LogY ^ 2) = N3.frac (40778321350406202414289) (3988355792855439084311761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P07LogH0 = N3.frac (3508806612930666496824537184183238950609481594130750716106799249839909971702739090148589177108866846551413211470175032134928428) (3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P07LogH1 = N3.frac (294058095252722201034339597926108891307063884232670309045967966436260199664614038948188929548641730467) (876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065) := rfl
  have hInt19 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40778321350406202414289 : Int) * (294058095252722201034339597926108891307063884232670309045967966436260199664614038948188929548641730467 : Int) * (3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465 : Int) = (11991195503903862484290482996920240682483971565295466465495562336887672658386158116486631580349140762370172372426390207442963 : Int) * 3988355792855439084311761 * 876756136874949888484578453086739438442882931665096069791681134231563186212073823438257163835661861065 := rfl
  have hBridge23 : ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH1) = N3.frac (11991195503903862484290482996920240682483971565295466465495562336887672658386158116486631580349140762370172372426390207442963) (3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465 + (11991195503903862484290482996920240682483971565295466465495562336887672658386158116486631580349140762370172372426390207442963 : Int) * 1) * (3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465 : Int) = (3508806612930666496824537184183238950609481594130750716106799249839909971702739090148589177108866846551413211470175032134928428 : Int) * 1 * 3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH1)) = N3.frac (3508806612930666496824537184183238950609481594130750716106799249839909971702739090148589177108866846551413211470175032134928428) (3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3508806612930666496824537184183238950609481594130750716106799249839909971702739090148589177108866846551413211470175032134928428 : Int) * 3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465 = (3508806612930666496824537184183238950609481594130750716106799249839909971702739090148589177108866846551413211470175032134928428 : Int) * 3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P07LogY ^ 2) * q11EdgeS002G030082P07LogH1)) = q11EdgeS002G030082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P07LogY ^ 2) 0 5 q11EdgeS002G030082P07LogH1 q11EdgeS002G030082P07LogH0 q11EdgeS002G030082P07LogH1_exact hBridge32
theorem q11EdgeS002G030082P07LogP0_exact : (q11EdgeS002G030082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P07LogP0 := by
  have hBridge1 : q11EdgeS002G030082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082P07LogP1_exact : (q11EdgeS002G030082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P07LogP1 := by
  have hBridge1 : q11EdgeS002G030082P07LogP1 = N3.frac (40778321350406202414289) (3988355792855439084311761) := rfl
  have hBridge2 : q11EdgeS002G030082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P07LogY = N3.frac (-201936428983) (1997086826569) := rfl
  have hInt4 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201936428983 : Int) * (-201936428983 : Int) * (3988355792855439084311761 : Int) = (40778321350406202414289 : Int) * 1997086826569 * 1997086826569 := rfl
  have hBridge8 : (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) = N3.frac (40778321350406202414289) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P07LogY ^ 2) = (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) := pow_two q11EdgeS002G030082P07LogY
  have hBridge10 : (q11EdgeS002G030082P07LogY ^ 2) = N3.frac (40778321350406202414289) (3988355792855439084311761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40778321350406202414289 : Int) * (3988355792855439084311761 : Int) = (40778321350406202414289 : Int) * 1 * 3988355792855439084311761 := rfl
  have hBridge15 : (q11EdgeS002G030082P07LogP0 * (q11EdgeS002G030082P07LogY ^ 2)) = N3.frac (40778321350406202414289) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40778321350406202414289 : Int) * 3988355792855439084311761 = (40778321350406202414289 : Int) * 3988355792855439084311761 := rfl
  have hBridge19 : (q11EdgeS002G030082P07LogP0 * (q11EdgeS002G030082P07LogY ^ 2)) = q11EdgeS002G030082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P07LogY ^ 2) 0 q11EdgeS002G030082P07LogP0 q11EdgeS002G030082P07LogP1 q11EdgeS002G030082P07LogP0_exact hBridge19
theorem q11EdgeS002G030082P07LogP2_exact : (q11EdgeS002G030082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P07LogP2 := by
  have hBridge1 : q11EdgeS002G030082P07LogP2 = N3.frac (1662871492156994327666210347941674212391375521) (15906981930403538117967752663107568144631042921121) := rfl
  have hBridge2 : q11EdgeS002G030082P07LogP1 = N3.frac (40778321350406202414289) (3988355792855439084311761) := rfl
  have hBridge3 : q11EdgeS002G030082P07LogY = N3.frac (-201936428983) (1997086826569) := rfl
  have hInt4 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201936428983 : Int) * (-201936428983 : Int) * (3988355792855439084311761 : Int) = (40778321350406202414289 : Int) * 1997086826569 * 1997086826569 := rfl
  have hBridge8 : (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) = N3.frac (40778321350406202414289) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P07LogY ^ 2) = (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) := pow_two q11EdgeS002G030082P07LogY
  have hBridge10 : (q11EdgeS002G030082P07LogY ^ 2) = N3.frac (40778321350406202414289) (3988355792855439084311761) := hBridge9.trans hBridge8
  have hInt11 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15906981930403538117967752663107568144631042921121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40778321350406202414289 : Int) * (40778321350406202414289 : Int) * (15906981930403538117967752663107568144631042921121 : Int) = (1662871492156994327666210347941674212391375521 : Int) * 3988355792855439084311761 * 3988355792855439084311761 := rfl
  have hBridge15 : (q11EdgeS002G030082P07LogP1 * (q11EdgeS002G030082P07LogY ^ 2)) = N3.frac (1662871492156994327666210347941674212391375521) (15906981930403538117967752663107568144631042921121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15906981930403538117967752663107568144631042921121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15906981930403538117967752663107568144631042921121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1662871492156994327666210347941674212391375521 : Int) * 15906981930403538117967752663107568144631042921121 = (1662871492156994327666210347941674212391375521 : Int) * 15906981930403538117967752663107568144631042921121 := rfl
  have hBridge19 : (q11EdgeS002G030082P07LogP1 * (q11EdgeS002G030082P07LogY ^ 2)) = q11EdgeS002G030082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P07LogY ^ 2) 1 q11EdgeS002G030082P07LogP1 q11EdgeS002G030082P07LogP2 q11EdgeS002G030082P07LogP1_exact hBridge19
theorem q11EdgeS002G030082P07LogP3_exact : (q11EdgeS002G030082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P07LogP3 := by
  have hBridge1 : q11EdgeS002G030082P07LogP3 = N3.frac (67809108071607381758466444129176595080164885750691742646791815219569) (63442703528971746206797596594726449855536956962567376909578751065295604081) := rfl
  have hBridge2 : q11EdgeS002G030082P07LogP2 = N3.frac (1662871492156994327666210347941674212391375521) (15906981930403538117967752663107568144631042921121) := rfl
  have hBridge3 : q11EdgeS002G030082P07LogY = N3.frac (-201936428983) (1997086826569) := rfl
  have hInt4 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201936428983 : Int) * (-201936428983 : Int) * (3988355792855439084311761 : Int) = (40778321350406202414289 : Int) * 1997086826569 * 1997086826569 := rfl
  have hBridge8 : (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) = N3.frac (40778321350406202414289) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P07LogY ^ 2) = (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) := pow_two q11EdgeS002G030082P07LogY
  have hBridge10 : (q11EdgeS002G030082P07LogY ^ 2) = N3.frac (40778321350406202414289) (3988355792855439084311761) := hBridge9.trans hBridge8
  have hInt11 : (15906981930403538117967752663107568144631042921121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63442703528971746206797596594726449855536956962567376909578751065295604081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1662871492156994327666210347941674212391375521 : Int) * (40778321350406202414289 : Int) * (63442703528971746206797596594726449855536956962567376909578751065295604081 : Int) = (67809108071607381758466444129176595080164885750691742646791815219569 : Int) * 15906981930403538117967752663107568144631042921121 * 3988355792855439084311761 := rfl
  have hBridge15 : (q11EdgeS002G030082P07LogP2 * (q11EdgeS002G030082P07LogY ^ 2)) = N3.frac (67809108071607381758466444129176595080164885750691742646791815219569) (63442703528971746206797596594726449855536956962567376909578751065295604081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63442703528971746206797596594726449855536956962567376909578751065295604081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63442703528971746206797596594726449855536956962567376909578751065295604081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67809108071607381758466444129176595080164885750691742646791815219569 : Int) * 63442703528971746206797596594726449855536956962567376909578751065295604081 = (67809108071607381758466444129176595080164885750691742646791815219569 : Int) * 63442703528971746206797596594726449855536956962567376909578751065295604081 := rfl
  have hBridge19 : (q11EdgeS002G030082P07LogP2 * (q11EdgeS002G030082P07LogY ^ 2)) = q11EdgeS002G030082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P07LogY ^ 2) 2 q11EdgeS002G030082P07LogP2 q11EdgeS002G030082P07LogP3 q11EdgeS002G030082P07LogP2_exact hBridge19
theorem q11EdgeS002G030082P07LogP4_exact : (q11EdgeS002G030082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P07LogP4 := by
  have hBridge1 : q11EdgeS002G030082P07LogP4 = N3.frac (2765141599428428847788343377454587272949257185234939402530509027588348988820703702438021441) (253032074134184672001321342882175884110500124578671304413183588522817658358462863907144924627896641) := rfl
  have hBridge2 : q11EdgeS002G030082P07LogP3 = N3.frac (67809108071607381758466444129176595080164885750691742646791815219569) (63442703528971746206797596594726449855536956962567376909578751065295604081) := rfl
  have hBridge3 : q11EdgeS002G030082P07LogY = N3.frac (-201936428983) (1997086826569) := rfl
  have hInt4 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201936428983 : Int) * (-201936428983 : Int) * (3988355792855439084311761 : Int) = (40778321350406202414289 : Int) * 1997086826569 * 1997086826569 := rfl
  have hBridge8 : (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) = N3.frac (40778321350406202414289) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P07LogY ^ 2) = (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) := pow_two q11EdgeS002G030082P07LogY
  have hBridge10 : (q11EdgeS002G030082P07LogY ^ 2) = N3.frac (40778321350406202414289) (3988355792855439084311761) := hBridge9.trans hBridge8
  have hInt11 : (63442703528971746206797596594726449855536956962567376909578751065295604081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (253032074134184672001321342882175884110500124578671304413183588522817658358462863907144924627896641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67809108071607381758466444129176595080164885750691742646791815219569 : Int) * (40778321350406202414289 : Int) * (253032074134184672001321342882175884110500124578671304413183588522817658358462863907144924627896641 : Int) = (2765141599428428847788343377454587272949257185234939402530509027588348988820703702438021441 : Int) * 63442703528971746206797596594726449855536956962567376909578751065295604081 * 3988355792855439084311761 := rfl
  have hBridge15 : (q11EdgeS002G030082P07LogP3 * (q11EdgeS002G030082P07LogY ^ 2)) = N3.frac (2765141599428428847788343377454587272949257185234939402530509027588348988820703702438021441) (253032074134184672001321342882175884110500124578671304413183588522817658358462863907144924627896641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (253032074134184672001321342882175884110500124578671304413183588522817658358462863907144924627896641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (253032074134184672001321342882175884110500124578671304413183588522817658358462863907144924627896641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2765141599428428847788343377454587272949257185234939402530509027588348988820703702438021441 : Int) * 253032074134184672001321342882175884110500124578671304413183588522817658358462863907144924627896641 = (2765141599428428847788343377454587272949257185234939402530509027588348988820703702438021441 : Int) * 253032074134184672001321342882175884110500124578671304413183588522817658358462863907144924627896641 := rfl
  have hBridge19 : (q11EdgeS002G030082P07LogP3 * (q11EdgeS002G030082P07LogY ^ 2)) = q11EdgeS002G030082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P07LogY ^ 2) 3 q11EdgeS002G030082P07LogP3 q11EdgeS002G030082P07LogP4 q11EdgeS002G030082P07LogP3_exact hBridge19
theorem q11EdgeS002G030082P07LogP5_exact : (q11EdgeS002G030082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P07LogP5 := by
  have hBridge1 : q11EdgeS002G030082P07LogP5 = N3.frac (112757832720868655074262077770421184425938769505036875094197713175058218545064710177658878494166310714722546770449) (1009181938651302347572942770905142484827416341288731673778154022367394602898803154987619782259312469203187024270634528694801) := rfl
  have hBridge2 : q11EdgeS002G030082P07LogP4 = N3.frac (2765141599428428847788343377454587272949257185234939402530509027588348988820703702438021441) (253032074134184672001321342882175884110500124578671304413183588522817658358462863907144924627896641) := rfl
  have hBridge3 : q11EdgeS002G030082P07LogY = N3.frac (-201936428983) (1997086826569) := rfl
  have hInt4 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201936428983 : Int) * (-201936428983 : Int) * (3988355792855439084311761 : Int) = (40778321350406202414289 : Int) * 1997086826569 * 1997086826569 := rfl
  have hBridge8 : (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) = N3.frac (40778321350406202414289) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P07LogY ^ 2) = (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) := pow_two q11EdgeS002G030082P07LogY
  have hBridge10 : (q11EdgeS002G030082P07LogY ^ 2) = N3.frac (40778321350406202414289) (3988355792855439084311761) := hBridge9.trans hBridge8
  have hInt11 : (253032074134184672001321342882175884110500124578671304413183588522817658358462863907144924627896641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1009181938651302347572942770905142484827416341288731673778154022367394602898803154987619782259312469203187024270634528694801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2765141599428428847788343377454587272949257185234939402530509027588348988820703702438021441 : Int) * (40778321350406202414289 : Int) * (1009181938651302347572942770905142484827416341288731673778154022367394602898803154987619782259312469203187024270634528694801 : Int) = (112757832720868655074262077770421184425938769505036875094197713175058218545064710177658878494166310714722546770449 : Int) * 253032074134184672001321342882175884110500124578671304413183588522817658358462863907144924627896641 * 3988355792855439084311761 := rfl
  have hBridge15 : (q11EdgeS002G030082P07LogP4 * (q11EdgeS002G030082P07LogY ^ 2)) = N3.frac (112757832720868655074262077770421184425938769505036875094197713175058218545064710177658878494166310714722546770449) (1009181938651302347572942770905142484827416341288731673778154022367394602898803154987619782259312469203187024270634528694801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1009181938651302347572942770905142484827416341288731673778154022367394602898803154987619782259312469203187024270634528694801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1009181938651302347572942770905142484827416341288731673778154022367394602898803154987619782259312469203187024270634528694801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112757832720868655074262077770421184425938769505036875094197713175058218545064710177658878494166310714722546770449 : Int) * 1009181938651302347572942770905142484827416341288731673778154022367394602898803154987619782259312469203187024270634528694801 = (112757832720868655074262077770421184425938769505036875094197713175058218545064710177658878494166310714722546770449 : Int) * 1009181938651302347572942770905142484827416341288731673778154022367394602898803154987619782259312469203187024270634528694801 := rfl
  have hBridge19 : (q11EdgeS002G030082P07LogP4 * (q11EdgeS002G030082P07LogY ^ 2)) = q11EdgeS002G030082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P07LogY ^ 2) 4 q11EdgeS002G030082P07LogP4 q11EdgeS002G030082P07LogP5 q11EdgeS002G030082P07LogP4_exact hBridge19
theorem q11EdgeS002G030082P07LogP6_exact : (q11EdgeS002G030082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P07LogP6 := by
  have hBridge1 : q11EdgeS002G030082P07LogP6 = N3.frac (4598075137466929371641779170965356229944008981686181390879237736496888086176389600240326016135617025223110644510382433421089103680545761) (4024976631065004059789581288814770570255903234484768774737899266692182987874612179800324271260961000762633633170927830669111927836481574302703854561) := rfl
  have hBridge2 : q11EdgeS002G030082P07LogP5 = N3.frac (112757832720868655074262077770421184425938769505036875094197713175058218545064710177658878494166310714722546770449) (1009181938651302347572942770905142484827416341288731673778154022367394602898803154987619782259312469203187024270634528694801) := rfl
  have hBridge3 : q11EdgeS002G030082P07LogY = N3.frac (-201936428983) (1997086826569) := rfl
  have hInt4 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201936428983 : Int) * (-201936428983 : Int) * (3988355792855439084311761 : Int) = (40778321350406202414289 : Int) * 1997086826569 * 1997086826569 := rfl
  have hBridge8 : (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) = N3.frac (40778321350406202414289) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P07LogY ^ 2) = (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) := pow_two q11EdgeS002G030082P07LogY
  have hBridge10 : (q11EdgeS002G030082P07LogY ^ 2) = N3.frac (40778321350406202414289) (3988355792855439084311761) := hBridge9.trans hBridge8
  have hInt11 : (1009181938651302347572942770905142484827416341288731673778154022367394602898803154987619782259312469203187024270634528694801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4024976631065004059789581288814770570255903234484768774737899266692182987874612179800324271260961000762633633170927830669111927836481574302703854561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112757832720868655074262077770421184425938769505036875094197713175058218545064710177658878494166310714722546770449 : Int) * (40778321350406202414289 : Int) * (4024976631065004059789581288814770570255903234484768774737899266692182987874612179800324271260961000762633633170927830669111927836481574302703854561 : Int) = (4598075137466929371641779170965356229944008981686181390879237736496888086176389600240326016135617025223110644510382433421089103680545761 : Int) * 1009181938651302347572942770905142484827416341288731673778154022367394602898803154987619782259312469203187024270634528694801 * 3988355792855439084311761 := rfl
  have hBridge15 : (q11EdgeS002G030082P07LogP5 * (q11EdgeS002G030082P07LogY ^ 2)) = N3.frac (4598075137466929371641779170965356229944008981686181390879237736496888086176389600240326016135617025223110644510382433421089103680545761) (4024976631065004059789581288814770570255903234484768774737899266692182987874612179800324271260961000762633633170927830669111927836481574302703854561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4024976631065004059789581288814770570255903234484768774737899266692182987874612179800324271260961000762633633170927830669111927836481574302703854561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4024976631065004059789581288814770570255903234484768774737899266692182987874612179800324271260961000762633633170927830669111927836481574302703854561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4598075137466929371641779170965356229944008981686181390879237736496888086176389600240326016135617025223110644510382433421089103680545761 : Int) * 4024976631065004059789581288814770570255903234484768774737899266692182987874612179800324271260961000762633633170927830669111927836481574302703854561 = (4598075137466929371641779170965356229944008981686181390879237736496888086176389600240326016135617025223110644510382433421089103680545761 : Int) * 4024976631065004059789581288814770570255903234484768774737899266692182987874612179800324271260961000762633633170927830669111927836481574302703854561 := rfl
  have hBridge19 : (q11EdgeS002G030082P07LogP5 * (q11EdgeS002G030082P07LogY ^ 2)) = q11EdgeS002G030082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P07LogY ^ 2) 5 q11EdgeS002G030082P07LogP5 q11EdgeS002G030082P07LogP6 q11EdgeS002G030082P07LogP5_exact hBridge19
def q11EdgeS002G030082P07LogPositive : QI := ⟨((269502778829 : Rat) / 549755813888), ((539005557661 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082P07LogPositive_exact : logPos q11EdgeS002G030082P07LogArgument q11EdgeS002G030082P07LogK = q11EdgeS002G030082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082P07LogArgument q11EdgeS002G030082P07LogK q11EdgeS002G030082P07LogDown q11EdgeS002G030082P07LogUp q11EdgeS002G030082P07LogY q11EdgeS002G030082P07LogH0 q11EdgeS002G030082P07LogP6 q11EdgeS002G030082P07LogPositive
    q11EdgeS002G030082P07LogDown_exact q11EdgeS002G030082P07LogUp_exact q11EdgeS002G030082P07LogY_exact q11EdgeS002G030082P07LogH0_exact q11EdgeS002G030082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P07LogDown = N3.frac (897575198793) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G030082P07LogUp = N3.frac (448787599397) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G030082P07LogY = N3.frac (-201936428983) (1997086826569) := rfl
  have hBridge7 : q11EdgeS002G030082P07LogH0 = N3.frac (3508806612930666496824537184183238950609481594130750716106799249839909971702739090148589177108866846551413211470175032134928428) (3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465) := rfl
  have hBridge8 : q11EdgeS002G030082P07LogP6 = N3.frac (4598075137466929371641779170965356229944008981686181390879237736496888086176389600240326016135617025223110644510382433421089103680545761) (4024976631065004059789581288814770570255903234484768774737899266692182987874612179800324271260961000762633633170927830669111927836481574302703854561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (897575198793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897575198792 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1997086826569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997086826568 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-201936428983 : Int) * 1 < (0 : Int) * 1997086826569 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201936428982 rfl
  have hBridge16 : q11EdgeS002G030082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G030082P07LogY) = N3.frac (201936428983) (1997086826569) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-201936428983) (1997086826569))
  have hInt18 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6983444005086366449385789827468756040007537719707252648990932856823408466794929318412022221082334265944768363123082228299391446714723319585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-201936428983 : Int) * (3508806612930666496824537184183238950609481594130750716106799249839909971702739090148589177108866846551413211470175032134928428 : Int) * (6983444005086366449385789827468756040007537719707252648990932856823408466794929318412022221082334265944768363123082228299391446714723319585 : Int) = (-708555877407154304538865548105661423208671024499629971599577060958734654119863711864368613280887099218232612436334961399294717374609828724 : Int) * 1997086826569 * 3496815417426762634340246701186318709926997622565455249641303687503022299044352932032102545528517705789043039097748641927485465 := rfl
  have hBridge22 : (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogH0) = N3.frac (-708555877407154304538865548105661423208671024499629971599577060958734654119863711864368613280887099218232612436334961399294717374609828724) (6983444005086366449385789827468756040007537719707252648990932856823408466794929318412022221082334265944768363123082228299391446714723319585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6983444005086366449385789827468756040007537719707252648990932856823408466794929318412022221082334265944768363123082228299391446714723319585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6983444005086366449385789827468756040007537719707252648990932856823408466794929318412022221082334265944768363123082228299391446714723319585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-708555877407154304538865548105661423208671024499629971599577060958734654119863711864368613280887099218232612436334961399294717374609828724 : Int) * (6983444005086366449385789827468756040007537719707252648990932856823408466794929318412022221082334265944768363123082228299391446714723319585 : Int) = (-1417111754814308609077731096211322846417342048999259943199154121917469308239727423728737226561774198436465224872669922798589434749219657448 : Int) * 1 * 6983444005086366449385789827468756040007537719707252648990932856823408466794929318412022221082334265944768363123082228299391446714723319585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogH0)) = N3.frac (-1417111754814308609077731096211322846417342048999259943199154121917469308239727423728737226561774198436465224872669922798589434749219657448) (6983444005086366449385789827468756040007537719707252648990932856823408466794929318412022221082334265944768363123082228299391446714723319585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4024976631065004059789581288814770570255903234484768774737899266692182987874612179800324271260961000762633633170927830669111927836481574302703854561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8038227807147993660518276433968351213406176252795929558107053661251883925013557844239025242969700133070318391304115114100300131852424721170628019901431606631209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201936428983 : Int) * (4598075137466929371641779170965356229944008981686181390879237736496888086176389600240326016135617025223110644510382433421089103680545761 : Int) * (8038227807147993660518276433968351213406176252795929558107053661251883925013557844239025242969700133070318391304115114100300131852424721170628019901431606631209 : Int) = (928518873455588545567616953673414273881384987796585716031741355105277508214657282520270354290137339510852402395522201072708485519901652984858191063 : Int) * 1997086826569 * 4024976631065004059789581288814770570255903234484768774737899266692182987874612179800324271260961000762633633170927830669111927836481574302703854561 := rfl
  have hBridge32 : ((-q11EdgeS002G030082P07LogY) * q11EdgeS002G030082P07LogP6) = N3.frac (928518873455588545567616953673414273881384987796585716031741355105277508214657282520270354290137339510852402395522201072708485519901652984858191063) (8038227807147993660518276433968351213406176252795929558107053661251883925013557844239025242969700133070318391304115114100300131852424721170628019901431606631209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1997086826569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-201936428983 : Int) * (-201936428983 : Int) * (3988355792855439084311761 : Int) = (40778321350406202414289 : Int) * 1997086826569 * 1997086826569 := rfl
  have hBridge37 : (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) = N3.frac (40778321350406202414289) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G030082P07LogY ^ 2) = (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogY) := pow_two q11EdgeS002G030082P07LogY
  have hBridge39 : (q11EdgeS002G030082P07LogY ^ 2) = N3.frac (40778321350406202414289) (3988355792855439084311761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3988355792855439084311761 - (40778321350406202414289 : Int) * 1) * (3988355792855439084311761 : Int) = (3947577471505032881897472 : Int) * 1 * 3988355792855439084311761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G030082P07LogY ^ 2)) = N3.frac (3947577471505032881897472) (3988355792855439084311761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8038227807147993660518276433968351213406176252795929558107053661251883925013557844239025242969700133070318391304115114100300131852424721170628019901431606631209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3988355792855439084311761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7956042201441794648283981953923392752386474153220277266810749380422982944272609389178914415260136426244731526670285095569074702974856850467383899915974730579968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3947577471505032881897472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (928518873455588545567616953673414273881384987796585716031741355105277508214657282520270354290137339510852402395522201072708485519901652984858191063 : Int) * 3988355792855439084311761 * (7956042201441794648283981953923392752386474153220277266810749380422982944272609389178914415260136426244731526670285095569074702974856850467383899915974730579968 : Int) = (928518873455588545567616953673414273881384987796585716031741355105277508214657282520270354290137339510852402395522201072708485519901652984858191063 : Int) * 8038227807147993660518276433968351213406176252795929558107053661251883925013557844239025242969700133070318391304115114100300131852424721170628019901431606631209 * (3947577471505032881897472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G030082P07LogY) * q11EdgeS002G030082P07LogP6) / ((1 : Rat) - (q11EdgeS002G030082P07LogY ^ 2))) = N3.frac (928518873455588545567616953673414273881384987796585716031741355105277508214657282520270354290137339510852402395522201072708485519901652984858191063) (7956042201441794648283981953923392752386474153220277266810749380422982944272609389178914415260136426244731526670285095569074702974856850467383899915974730579968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7956042201441794648283981953923392752386474153220277266810749380422982944272609389178914415260136426244731526670285095569074702974856850467383899915974730579968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3978021100720897324141990976961696376193237076610138633405374690211491472136304694589457207630068213122365763335142547784537351487428425233691949957987365289984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (928518873455588545567616953673414273881384987796585716031741355105277508214657282520270354290137339510852402395522201072708485519901652984858191063 : Int) * (3978021100720897324141990976961696376193237076610138633405374690211491472136304694589457207630068213122365763335142547784537351487428425233691949957987365289984 : Int) = (928518873455588545567616953673414273881384987796585716031741355105277508214657282520270354290137339510852402395522201072708485519901652984858191063 : Int) * 1 * 7956042201441794648283981953923392752386474153220277266810749380422982944272609389178914415260136426244731526670285095569074702974856850467383899915974730579968 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G030082P07LogY) * q11EdgeS002G030082P07LogP6) / ((1 : Rat) - (q11EdgeS002G030082P07LogY ^ 2)))) = N3.frac (928518873455588545567616953673414273881384987796585716031741355105277508214657282520270354290137339510852402395522201072708485519901652984858191063) (3978021100720897324141990976961696376193237076610138633405374690211491472136304694589457207630068213122365763335142547784537351487428425233691949957987365289984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G030082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G030082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G030082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G030082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((448787599397 : Int) * 1099511627776 - (897575198793 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G030082P07LogUp - q11EdgeS002G030082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (897575198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (897575198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (897575198793 : Int) = (1 : Int) * 1099511627776 * (897575198793 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G030082P07LogUp - q11EdgeS002G030082P07LogDown) / q11EdgeS002G030082P07LogDown) = N3.frac (1) (897575198793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6983444005086366449385789827468756040007537719707252648990932856823408466794929318412022221082334265944768363123082228299391446714723319585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3978021100720897324141990976961696376193237076610138633405374690211491472136304694589457207630068213122365763335142547784537351487428425233691949957987365289984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1417111754814308609077731096211322846417342048999259943199154121917469308239727423728737226561774198436465224872669922798589434749219657448 : Int) * 3978021100720897324141990976961696376193237076610138633405374690211491472136304694589457207630068213122365763335142547784537351487428425233691949957987365289984 - (928518873455588545567616953673414273881384987796585716031741355105277508214657282520270354290137339510852402395522201072708485519901652984858191063 : Int) * 6983444005086366449385789827468756040007537719707252648990932856823408466794929318412022221082334265944768363123082228299391446714723319585) * (656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360 : Int) = (-133194248521818169593673776416739799371017889085111756342846548484083764591186148459506263340169158655791047677376028080965489514714808340432634422600792365743763 : Int) * 6983444005086366449385789827468756040007537719707252648990932856823408466794929318412022221082334265944768363123082228299391446714723319585 * 3978021100720897324141990976961696376193237076610138633405374690211491472136304694589457207630068213122365763335142547784537351487428425233691949957987365289984 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P07LogY) * q11EdgeS002G030082P07LogP6) / ((1 : Rat) - (q11EdgeS002G030082P07LogY ^ 2))))) = N3.frac (-133194248521818169593673776416739799371017889085111756342846548484083764591186148459506263340169158655791047677376028080965489514714808340432634422600792365743763) (656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G030082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (62596653139014058922140933151119222838581477893893516017140085590829476633309390507436794210334897533911738486318447149700990962545937553745190786654273536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-133194248521818169593673776416739799371017889085111756342846548484083764591186148459506263340169158655791047677376028080965489514714808340432634422600792365743763 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360) * (62596653139014058922140933151119222838581477893893516017140085590829476633309390507436794210334897533911738486318447149700990962545937553745190786654273536000000000000000000000 : Int) = (30686300244967533490068932108857954401295586745442324786761882850029553150358822736274834831479727736166331525852290343499693115284180649940275227404339925171825618433423516637 : Int) * 656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P07LogY) * q11EdgeS002G030082P07LogP6) / ((1 : Rat) - (q11EdgeS002G030082P07LogY ^ 2))))) + ((q11EdgeS002G030082P07LogK : Rat) * L2.lo)) = N3.frac (30686300244967533490068932108857954401295586745442324786761882850029553150358822736274834831479727736166331525852290343499693115284180649940275227404339925171825618433423516637) (62596653139014058922140933151119222838581477893893516017140085590829476633309390507436794210334897533911738486318447149700990962545937553745190786654273536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6983444005086366449385789827468756040007537719707252648990932856823408466794929318412022221082334265944768363123082228299391446714723319585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3978021100720897324141990976961696376193237076610138633405374690211491472136304694589457207630068213122365763335142547784537351487428425233691949957987365289984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1417111754814308609077731096211322846417342048999259943199154121917469308239727423728737226561774198436465224872669922798589434749219657448 : Int) * 3978021100720897324141990976961696376193237076610138633405374690211491472136304694589457207630068213122365763335142547784537351487428425233691949957987365289984 + (928518873455588545567616953673414273881384987796585716031741355105277508214657282520270354290137339510852402395522201072708485519901652984858191063 : Int) * 6983444005086366449385789827468756040007537719707252648990932856823408466794929318412022221082334265944768363123082228299391446714723319585) * (656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360 : Int) = (-133194248521511758365433432196702485776305662374730899296873675197793289944001406881795426436937469438875302355337446788174967188360814540211066877115789162692973 : Int) * 6983444005086366449385789827468756040007537719707252648990932856823408466794929318412022221082334265944768363123082228299391446714723319585 * 3978021100720897324141990976961696376193237076610138633405374690211491472136304694589457207630068213122365763335142547784537351487428425233691949957987365289984 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P07LogY) * q11EdgeS002G030082P07LogP6) / ((1 : Rat) - (q11EdgeS002G030082P07LogY ^ 2))))) = N3.frac (-133194248521511758365433432196702485776305662374730899296873675197793289944001406881795426436937469438875302355337446788174967188360814540211066877115789162692973) (656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (897575198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-133194248521511758365433432196702485776305662374730899296873675197793289944001406881795426436937469438875302355337446788174967188360814540211066877115789162692973 : Int) * 897575198793 + (1 : Int) * 656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360) * (656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360 : Int) = (-133194248520780484281098664615918733082152939122223230765682718950718536748832775663518642324511748604613386136931096850513183646277408717177970019532706342617453 : Int) * 656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360 * 897575198793 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P07LogY) * q11EdgeS002G030082P07LogP6) / ((1 : Rat) - (q11EdgeS002G030082P07LogY ^ 2))))) + ((q11EdgeS002G030082P07LogUp - q11EdgeS002G030082P07LogDown) / q11EdgeS002G030082P07LogDown)) = N3.frac (-133194248520780484281098664615918733082152939122223230765682718950718536748832775663518642324511748604613386136931096850513183646277408717177970019532706342617453) (656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G030082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (62596653139014058922140933151119222838581477893893516017140085590829476633309390507436794210334897533911738486318447149700990962545937553745190786654273536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-133194248520780484281098664615918733082152939122223230765682718950718536748832775663518642324511748604613386136931096850513183646277408717177970019532706342617453 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360) * (62596653139014058922140933151119222838581477893893516017140085590829476633309390507436794210334897533911738486318447149700990962545937553745190786654273536000000000000000000000 : Int) = (30686300245066494873243016322347488240268477453801776603247832714512995525242976066111920279607464812523688739798050353801044301978106330447850554902157128053626190994980133923 : Int) * 656373481618948058483428511198679902071884117640672874511886823884896092902490274607260439258961255165190350950298520384448662995425690163559171743067915272847360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P07LogY) * q11EdgeS002G030082P07LogP6) / ((1 : Rat) - (q11EdgeS002G030082P07LogY ^ 2))))) + ((q11EdgeS002G030082P07LogUp - q11EdgeS002G030082P07LogDown) / q11EdgeS002G030082P07LogDown)) + ((q11EdgeS002G030082P07LogK : Rat) * L2.hi)) = N3.frac (30686300245066494873243016322347488240268477453801776603247832714512995525242976066111920279607464812523688739798050353801044301978106330447850554902157128053626190994980133923) (62596653139014058922140933151119222838581477893893516017140085590829476633309390507436794210334897533911738486318447149700990962545937553745190786654273536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (62596653139014058922140933151119222838581477893893516017140085590829476633309390507436794210334897533911738486318447149700990962545937553745190786654273536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (539005557658 : Int) * 62596653139014058922140933151119222838581477893893516017140085590829476633309390507436794210334897533911738486318447149700990962545937553745190786654273536000000000000000000000 ≤ (30686300244967533490068932108857954401295586745442324786761882850029553150358822736274834831479727736166331525852290343499693115284180649940275227404339925171825618433423516637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48651274306841797068925979180914895938426721729282988355719610535729656735521148536470897733153072905982172021930516020278628639402746068603943131948483529351361861946087309312 rfl
  have hInt115 : (30686300244967533490068932108857954401295586745442324786761882850029553150358822736274834831479727736166331525852290343499693115284180649940275227404339925171825618433423516637 : Int) * 1099511627776 < ((539005557658 : Int)+1) * 62596653139014058922140933151119222838581477893893516017140085590829476633309390507436794210334897533911738486318447149700990962545937553745190786654273536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13945378832172261853214953970204326900154756164610527661420475055099819897788241970965896477181824627929566464387931129422362323143191485141247654705790006648638138053912690687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P07LogY) * q11EdgeS002G030082P07LogP6) / ((1 : Rat) - (q11EdgeS002G030082P07LogY ^ 2))))) + ((q11EdgeS002G030082P07LogK : Rat) * L2.lo))) = N3.frac (539005557658) 1099511627776 := root129_rdn_cert (539005557658 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (62596653139014058922140933151119222838581477893893516017140085590829476633309390507436794210334897533911738486318447149700990962545937553745190786654273536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((539005557661 : Int)-1) * 62596653139014058922140933151119222838581477893893516017140085590829476633309390507436794210334897533911738486318447149700990962545937553745190786654273536000000000000000000000 < (30686300245066494873243016322347488240268477453801776603247832714512995525242976066111920279607464812523688739798050353801044301978106330447850554902157128053626190994980133923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32267159529515470376626161307193780945710323201002724053155774362841350585646817484127913713508312817157571749178793294944143580763533197174847386103722120317280094460206645247 rfl
  have hInt119 : (30686300245066494873243016322347488240268477453801776603247832714512995525242976066111920279607464812523688739798050353801044301978106330447850554902157128053626190994980133923 : Int) * 1099511627776 ≤ (539005557661 : Int) * 62596653139014058922140933151119222838581477893893516017140085590829476633309390507436794210334897533911738486318447149700990962545937553745190786654273536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30329493609498588545514771843925441892871154692890791963984311227988126047662573023308880496826584716754166737139653854756847381782404356570343400550551415682719905539793354752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P07LogY) * q11EdgeS002G030082P07LogP6) / ((1 : Rat) - (q11EdgeS002G030082P07LogY ^ 2))))) + ((q11EdgeS002G030082P07LogUp - q11EdgeS002G030082P07LogDown) / q11EdgeS002G030082P07LogDown)) + ((q11EdgeS002G030082P07LogK : Rat) * L2.hi))) = N3.frac (539005557661) 1099511627776 := root129_rup_cert (539005557661 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G030082P07LogPositive.lo = N3.frac (269502778829) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G030082P07LogPositive.hi = N3.frac (539005557661) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (539005557658 : Int) * 549755813888 = (269502778829 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P07LogY) * q11EdgeS002G030082P07LogP6) / ((1 : Rat) - (q11EdgeS002G030082P07LogY ^ 2))))) + ((q11EdgeS002G030082P07LogK : Rat) * L2.lo))) = q11EdgeS002G030082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (539005557661 : Int) * 1099511627776 = (539005557661 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G030082P07LogY * q11EdgeS002G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P07LogY) * q11EdgeS002G030082P07LogP6) / ((1 : Rat) - (q11EdgeS002G030082P07LogY ^ 2))))) + ((q11EdgeS002G030082P07LogUp - q11EdgeS002G030082P07LogDown) / q11EdgeS002G030082P07LogDown)) + ((q11EdgeS002G030082P07LogK : Rat) * L2.hi))) = q11EdgeS002G030082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G030082P07LogValue : QI := ⟨((269502778829 : Rat) / 549755813888), ((539005557661 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082P07LogValue_exact : logI q11EdgeS002G030082P07LogArgument = q11EdgeS002G030082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082P07LogArgument q11EdgeS002G030082P07LogK q11EdgeS002G030082P07LogPositive q11EdgeS002G030082P07LogValue q11EdgeS002G030082P07LogK_exact q11EdgeS002G030082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P07LogArgument = N3.frac (2527362977893361037006804485178866816249) (1547984495081351369045108611600219140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1547984495081351369045108611600219140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1547984495081351369045108611600219140624 rfl
  have hInt7 : (0 : Int) * 1547984495081351369045108611600219140625 < (2527362977893361037006804485178866816249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2527362977893361037006804485178866816248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P07LogPositive.lo = N3.frac (269502778829) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G030082P07LogPositive.hi = N3.frac (539005557661) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G030082P07LogValue.lo = N3.frac (269502778829) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G030082P07LogValue.hi = N3.frac (539005557661) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (269502778829 : Int) * 549755813888 = (269502778829 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G030082P07LogPositive.lo = q11EdgeS002G030082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (539005557661 : Int) * 1099511627776 = (539005557661 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G030082P07LogPositive.hi = q11EdgeS002G030082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082P07AtanMagnitude : Rat := ((49695165128677423307 : Rat) / 7599575035937500000)
def q11EdgeS002G030082P07AtanReduced : Rat := ((7599575035937500000 : Rat) / 49695165128677423307)
def q11EdgeS002G030082P07AtanRatio : Rat := ((-19296864984927423307 : Rat) / 206380235550647193228)
def q11EdgeS002G030082P07AtanDown : Rat := ((-102806004529 : Rat) / 1099511627776)
def q11EdgeS002G030082P07AtanUp : Rat := ((-6425375283 : Rat) / 68719476736)
def q11EdgeS002G030082P07AtanIndex : Nat := 1
theorem q11EdgeS002G030082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082P07AtanArgument = q11EdgeS002G030082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082P07AtanArgument = N3.frac (49695165128677423307) (7599575035937500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7599575035937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7599575035937499999 rfl
  have hInt5 : (0 : Int) * 7599575035937500000 ≤ (49695165128677423307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49695165128677423307 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082P07AtanMagnitude = N3.frac (49695165128677423307) (7599575035937500000) := rfl
  have hInt8 : (7599575035937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7599575035937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49695165128677423307 : Int) * 7599575035937500000 = (49695165128677423307 : Int) * 7599575035937500000 := rfl
  have hBridge11 : q11EdgeS002G030082P07AtanArgument = q11EdgeS002G030082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082P07AtanMagnitude = q11EdgeS002G030082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G030082P07AtanMagnitude = N3.frac (49695165128677423307) (7599575035937500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7599575035937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7599575035937499999 rfl
  have hInt5 : (1 : Int) * 7599575035937500000 < (49695165128677423307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42095590092739923306 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7599575035937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49695165128677423307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49695165128677423307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7599575035937500000 * (49695165128677423307 : Int) = (7599575035937500000 : Int) * 1 * (49695165128677423307 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082P07AtanMagnitude) = N3.frac (7599575035937500000) (49695165128677423307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082P07AtanReduced = N3.frac (7599575035937500000) (49695165128677423307) := rfl
  have hInt14 : (49695165128677423307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (49695165128677423307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7599575035937500000 : Int) * 49695165128677423307 = (7599575035937500000 : Int) * 49695165128677423307 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082P07AtanMagnitude) = q11EdgeS002G030082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082P07AtanIndex_exact : atIdx q11EdgeS002G030082P07AtanReduced = q11EdgeS002G030082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G030082P07AtanReduced = N3.frac (7599575035937500000) (49695165128677423307) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (49695165128677423307 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49695165128677423306 rfl
  have hInt12 : (1 : Int) * 49695165128677423307 ≤ (7599575035937500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11101435158822576693 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G030082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (49695165128677423307 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49695165128677423306 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (7599575035937500000 : Int) * 8 < (3 : Int) * 49695165128677423307 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88288895098532269920 rfl
  have hBridge25 : q11EdgeS002G030082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G030082P07AtanIndex]
theorem q11EdgeS002G030082P07AtanRatio_exact : (q11EdgeS002G030082P07AtanReduced - (q11EdgeS002G030082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082P07AtanReduced * ((q11EdgeS002G030082P07AtanIndex : Rat) / 4)) = q11EdgeS002G030082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G030082P07AtanReduced = N3.frac (7599575035937500000) (49695165128677423307) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G030082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G030082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G030082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (49695165128677423307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (198780660514709693228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7599575035937500000 : Int) * 4 - (1 : Int) * 49695165128677423307) * (198780660514709693228 : Int) = (-19296864984927423307 : Int) * 49695165128677423307 * 4 := rfl
  have hBridge16 : (q11EdgeS002G030082P07AtanReduced - ((q11EdgeS002G030082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-19296864984927423307) (198780660514709693228) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (49695165128677423307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49695165128677423307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7599575035937500000 : Int) * (1 : Int) * (49695165128677423307 : Int) = (1899893758984375000 : Int) * 49695165128677423307 * 4 := rfl
  have hBridge22 : (q11EdgeS002G030082P07AtanReduced * ((q11EdgeS002G030082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1899893758984375000) (49695165128677423307) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (49695165128677423307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49695165128677423307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 49695165128677423307 + (1899893758984375000 : Int) * 1) * (49695165128677423307 : Int) = (51595058887661798307 : Int) * 1 * 49695165128677423307 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082P07AtanReduced * ((q11EdgeS002G030082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (51595058887661798307) (49695165128677423307) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (198780660514709693228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49695165128677423307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (206380235550647193228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51595058887661798307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-19296864984927423307 : Int) * 49695165128677423307 * (206380235550647193228 : Int) = (-19296864984927423307 : Int) * 198780660514709693228 * (51595058887661798307 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082P07AtanReduced - ((q11EdgeS002G030082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P07AtanReduced * ((q11EdgeS002G030082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-19296864984927423307) (206380235550647193228) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082P07AtanRatio = N3.frac (-19296864984927423307) (206380235550647193228) := rfl
  have hInt35 : (206380235550647193228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (206380235550647193228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-19296864984927423307 : Int) * 206380235550647193228 = (-19296864984927423307 : Int) * 206380235550647193228 := rfl
  have hBridge38 : ((q11EdgeS002G030082P07AtanReduced - ((q11EdgeS002G030082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P07AtanReduced * ((q11EdgeS002G030082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082P07AtanDown_exact : rdn q11EdgeS002G030082P07AtanRatio = q11EdgeS002G030082P07AtanDown := by
  have hBridge1 : q11EdgeS002G030082P07AtanRatio = N3.frac (-19296864984927423307) (206380235550647193228) := rfl
  have hInt2 : 0 < (206380235550647193228 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-102806004529 : Int) * 206380235550647193228 ≤ (-19296864984927423307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164673250377935154380 rfl
  have hInt4 : (-19296864984927423307 : Int) * 1099511627776 < ((-102806004529 : Int)+1) * 206380235550647193228 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41706985172712038847 rfl
  have hBridge5 : (rdn q11EdgeS002G030082P07AtanRatio) = N3.frac (-102806004529) 1099511627776 := root129_rdn_cert (-102806004529 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P07AtanDown = N3.frac (-102806004529) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-102806004529 : Int) * 1099511627776 = (-102806004529 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082P07AtanRatio) = q11EdgeS002G030082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082P07AtanUp_exact : rup q11EdgeS002G030082P07AtanRatio = q11EdgeS002G030082P07AtanUp := by
  have hBridge1 : q11EdgeS002G030082P07AtanRatio = N3.frac (-19296864984927423307) (206380235550647193228) := rfl
  have hInt2 : 0 < (206380235550647193228 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-102806004528 : Int)-1) * 206380235550647193228 < (-19296864984927423307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164673250377935154379 rfl
  have hInt4 : (-19296864984927423307 : Int) * 1099511627776 ≤ (-102806004528 : Int) * 206380235550647193228 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41706985172712038848 rfl
  have hBridge5 : (rup q11EdgeS002G030082P07AtanRatio) = N3.frac (-102806004528) 1099511627776 := root129_rup_cert (-102806004528 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P07AtanUp = N3.frac (-6425375283) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-102806004528 : Int) * 68719476736 = (-6425375283 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082P07AtanRatio) = q11EdgeS002G030082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082P07AtanH0 : Rat := ((8921557159806387929764219405720211138740760096127214840152959462224754356573547672333775432217196117607959987157319639846693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G030082P07AtanH1 : Rat := ((2454204254098753317048641756359652078130149665684711428560226717521949354225638118461469868690535867 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G030082P07AtanH2 : Rat := ((1216830509436414082110530432591852729391948830266133734986139870518409640293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G030082P07AtanH3 : Rat := ((143711853042705423238307572268077501184641735028095 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G030082P07AtanH4 : Rat := ((13203062344655970005161367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G030082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P07AtanP1 : Rat := ((10569074567216768511841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G030082P07AtanP2 : Rat := ((111705337207388322619897291483419761757209281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G030082P07AtanP3 : Rat := ((1180622038500980924805889925054113840344447345795097345995563596321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G030082P07AtanP4 : Rat := ((12478082360616333979250616060179871369552832240680085070846496081312522869369577232536961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G030082P07AtanP5 : Rat := ((131881782925226273248815826944968017753019942613350279908119042476638025446955215764379161891107239240998655201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G030082P07AtanP6 : Rat := ((1393868397794211685137890922461475020184196069530221759683123229283171413467647870308266435493894679952029405908104609809603044735041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G030082P07AtanH6_exact : hsum (-q11EdgeS002G030082P07AtanDown ^ 2) 6 0 = q11EdgeS002G030082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G030082P07AtanDown = N3.frac (-102806004529) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102806004529 : Int) * (-102806004529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10569074567216768511841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P07AtanDown ^ 2) = (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) := pow_two q11EdgeS002G030082P07AtanDown
  have hBridge8 : (q11EdgeS002G030082P07AtanDown ^ 2) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P07AtanDown ^ 2)) = N3.frac (-10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082P07AtanH5_exact : hsum (-q11EdgeS002G030082P07AtanDown ^ 2) 5 1 = q11EdgeS002G030082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G030082P07AtanDown = N3.frac (-102806004529) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102806004529 : Int) * (-102806004529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10569074567216768511841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P07AtanDown ^ 2) = (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) := pow_two q11EdgeS002G030082P07AtanDown
  have hBridge8 : (q11EdgeS002G030082P07AtanDown ^ 2) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P07AtanDown ^ 2)) = N3.frac (-10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10569074567216768511841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH6)) = q11EdgeS002G030082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P07AtanDown ^ 2) 5 0 q11EdgeS002G030082P07AtanH6 q11EdgeS002G030082P07AtanH5 q11EdgeS002G030082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_542922e09f313f5c : q11EdgeS002G030082P07AtanH4 = N3.frac (13203062344655970005161367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P07AtanH4_exact : hsum (-q11EdgeS002G030082P07AtanDown ^ 2) 4 2 = q11EdgeS002G030082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G030082P07AtanDown = N3.frac (-102806004529) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102806004529 : Int) * (-102806004529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10569074567216768511841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P07AtanDown ^ 2) = (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) := pow_two q11EdgeS002G030082P07AtanDown
  have hBridge8 : (q11EdgeS002G030082P07AtanDown ^ 2) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P07AtanDown ^ 2)) = N3.frac (-10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P07AtanH4 = N3.frac (13203062344655970005161367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_542922e09f313f5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10569074567216768511841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10569074567216768511841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH5) = N3.frac (-10569074567216768511841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10569074567216768511841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13203062344655970005161367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH5)) = N3.frac (13203062344655970005161367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13203062344655970005161367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13203062344655970005161367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH5)) = q11EdgeS002G030082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P07AtanDown ^ 2) 4 1 q11EdgeS002G030082P07AtanH5 q11EdgeS002G030082P07AtanH4 q11EdgeS002G030082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_99b0bc45876b86f9 : q11EdgeS002G030082P07AtanH3 = N3.frac (143711853042705423238307572268077501184641735028095) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P07AtanH3_exact : hsum (-q11EdgeS002G030082P07AtanDown ^ 2) 3 3 = q11EdgeS002G030082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G030082P07AtanDown = N3.frac (-102806004529) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102806004529 : Int) * (-102806004529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10569074567216768511841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P07AtanDown ^ 2) = (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) := pow_two q11EdgeS002G030082P07AtanDown
  have hBridge8 : (q11EdgeS002G030082P07AtanDown ^ 2) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P07AtanDown ^ 2)) = N3.frac (-10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P07AtanH3 = N3.frac (143711853042705423238307572268077501184641735028095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99b0bc45876b86f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P07AtanH4 = N3.frac (13203062344655970005161367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_542922e09f313f5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10569074567216768511841 : Int) * (13203062344655970005161367 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-139544150436280809122460881547788251613655246647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH4) = N3.frac (-139544150436280809122460881547788251613655246647) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-139544150436280809122460881547788251613655246647 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143711853042705423238307572268077501184641735028095 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH4)) = N3.frac (143711853042705423238307572268077501184641735028095) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143711853042705423238307572268077501184641735028095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143711853042705423238307572268077501184641735028095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH4)) = q11EdgeS002G030082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P07AtanDown ^ 2) 3 2 q11EdgeS002G030082P07AtanH4 q11EdgeS002G030082P07AtanH3 q11EdgeS002G030082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_748299056eaf3b4f : q11EdgeS002G030082P07AtanH2 = N3.frac (1216830509436414082110530432591852729391948830266133734986139870518409640293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P07AtanH2_exact : hsum (-q11EdgeS002G030082P07AtanDown ^ 2) 2 4 = q11EdgeS002G030082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G030082P07AtanDown = N3.frac (-102806004529) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102806004529 : Int) * (-102806004529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10569074567216768511841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P07AtanDown ^ 2) = (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) := pow_two q11EdgeS002G030082P07AtanDown
  have hBridge8 : (q11EdgeS002G030082P07AtanDown ^ 2) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P07AtanDown ^ 2)) = N3.frac (-10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P07AtanH2 = N3.frac (1216830509436414082110530432591852729391948830266133734986139870518409640293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_748299056eaf3b4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P07AtanH3 = N3.frac (143711853042705423238307572268077501184641735028095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99b0bc45876b86f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10569074567216768511841 : Int) * (143711853042705423238307572268077501184641735028095 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1518901291001251658138947084597960415299502053734040598426645395475172895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH3) = N3.frac (-1518901291001251658138947084597960415299502053734040598426645395475172895) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1518901291001251658138947084597960415299502053734040598426645395475172895 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216830509436414082110530432591852729391948830266133734986139870518409640293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH3)) = N3.frac (1216830509436414082110530432591852729391948830266133734986139870518409640293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216830509436414082110530432591852729391948830266133734986139870518409640293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216830509436414082110530432591852729391948830266133734986139870518409640293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH3)) = q11EdgeS002G030082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P07AtanDown ^ 2) 2 3 q11EdgeS002G030082P07AtanH3 q11EdgeS002G030082P07AtanH2 q11EdgeS002G030082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0c8892858f9f835c : q11EdgeS002G030082P07AtanH1 = N3.frac (2454204254098753317048641756359652078130149665684711428560226717521949354225638118461469868690535867) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P07AtanH1_exact : hsum (-q11EdgeS002G030082P07AtanDown ^ 2) 1 5 = q11EdgeS002G030082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G030082P07AtanDown = N3.frac (-102806004529) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102806004529 : Int) * (-102806004529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10569074567216768511841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P07AtanDown ^ 2) = (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) := pow_two q11EdgeS002G030082P07AtanDown
  have hBridge8 : (q11EdgeS002G030082P07AtanDown ^ 2) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P07AtanDown ^ 2)) = N3.frac (-10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P07AtanH1 = N3.frac (2454204254098753317048641756359652078130149665684711428560226717521949354225638118461469868690535867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c8892858f9f835c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P07AtanH2 = N3.frac (1216830509436414082110530432591852729391948830266133734986139870518409640293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_748299056eaf3b4f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10569074567216768511841 : Int) * (1216830509436414082110530432591852729391948830266133734986139870518409640293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12860772389897828117608314266180614235974057637222520728606339512714429051001716815051341721209413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH2) = N3.frac (-12860772389897828117608314266180614235974057637222520728606339512714429051001716815051341721209413) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12860772389897828117608314266180614235974057637222520728606339512714429051001716815051341721209413 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454204254098753317048641756359652078130149665684711428560226717521949354225638118461469868690535867 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH2)) = N3.frac (2454204254098753317048641756359652078130149665684711428560226717521949354225638118461469868690535867) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454204254098753317048641756359652078130149665684711428560226717521949354225638118461469868690535867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454204254098753317048641756359652078130149665684711428560226717521949354225638118461469868690535867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH2)) = q11EdgeS002G030082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P07AtanDown ^ 2) 1 4 q11EdgeS002G030082P07AtanH2 q11EdgeS002G030082P07AtanH1 q11EdgeS002G030082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9eef1f13b200d5a0 : q11EdgeS002G030082P07AtanH0 = N3.frac (8921557159806387929764219405720211138740760096127214840152959462224754356573547672333775432217196117607959987157319639846693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P07AtanH0_exact : hsum (-q11EdgeS002G030082P07AtanDown ^ 2) 0 6 = q11EdgeS002G030082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G030082P07AtanDown = N3.frac (-102806004529) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102806004529 : Int) * (-102806004529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10569074567216768511841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P07AtanDown ^ 2) = (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) := pow_two q11EdgeS002G030082P07AtanDown
  have hBridge8 : (q11EdgeS002G030082P07AtanDown ^ 2) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P07AtanDown ^ 2)) = N3.frac (-10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P07AtanH0 = N3.frac (8921557159806387929764219405720211138740760096127214840152959462224754356573547672333775432217196117607959987157319639846693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9eef1f13b200d5a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P07AtanH1 = N3.frac (2454204254098753317048641756359652078130149665684711428560226717521949354225638118461469868690535867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c8892858f9f835c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10569074567216768511841 : Int) * (2454204254098753317048641756359652078130149665684711428560226717521949354225638118461469868690535867 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-25938667764750333393540525270225005811670476026044631805275208188589653714807067057945716898481468317444503728250424701147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH1) = N3.frac (-25938667764750333393540525270225005811670476026044631805275208188589653714807067057945716898481468317444503728250424701147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-25938667764750333393540525270225005811670476026044631805275208188589653714807067057945716898481468317444503728250424701147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8921557159806387929764219405720211138740760096127214840152959462224754356573547672333775432217196117607959987157319639846693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH1)) = N3.frac (8921557159806387929764219405720211138740760096127214840152959462224754356573547672333775432217196117607959987157319639846693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8921557159806387929764219405720211138740760096127214840152959462224754356573547672333775432217196117607959987157319639846693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8921557159806387929764219405720211138740760096127214840152959462224754356573547672333775432217196117607959987157319639846693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P07AtanDown ^ 2)) * q11EdgeS002G030082P07AtanH1)) = q11EdgeS002G030082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P07AtanDown ^ 2) 0 5 q11EdgeS002G030082P07AtanH1 q11EdgeS002G030082P07AtanH0 q11EdgeS002G030082P07AtanH1_exact hBridge33
theorem q11EdgeS002G030082P07AtanP0_exact : (q11EdgeS002G030082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G030082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a78796d57302c7ce : q11EdgeS002G030082P07AtanP1 = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P07AtanP1_exact : (q11EdgeS002G030082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G030082P07AtanP1 = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a78796d57302c7ce
  have hBridge2 : q11EdgeS002G030082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P07AtanDown = N3.frac (-102806004529) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102806004529 : Int) * (-102806004529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10569074567216768511841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P07AtanDown ^ 2) = (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) := pow_two q11EdgeS002G030082P07AtanDown
  have hBridge10 : (q11EdgeS002G030082P07AtanDown ^ 2) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10569074567216768511841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10569074567216768511841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P07AtanP0 * (q11EdgeS002G030082P07AtanDown ^ 2)) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10569074567216768511841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10569074567216768511841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P07AtanP0 * (q11EdgeS002G030082P07AtanDown ^ 2)) = q11EdgeS002G030082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P07AtanDown ^ 2) 0 q11EdgeS002G030082P07AtanP0 q11EdgeS002G030082P07AtanP1 q11EdgeS002G030082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_002c638c5b827903 : q11EdgeS002G030082P07AtanP2 = N3.frac (111705337207388322619897291483419761757209281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P07AtanP2_exact : (q11EdgeS002G030082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G030082P07AtanP2 = N3.frac (111705337207388322619897291483419761757209281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_002c638c5b827903
  have hBridge2 : q11EdgeS002G030082P07AtanP1 = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a78796d57302c7ce
  have hBridge3 : q11EdgeS002G030082P07AtanDown = N3.frac (-102806004529) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102806004529 : Int) * (-102806004529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10569074567216768511841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P07AtanDown ^ 2) = (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) := pow_two q11EdgeS002G030082P07AtanDown
  have hBridge10 : (q11EdgeS002G030082P07AtanDown ^ 2) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10569074567216768511841 : Int) * (10569074567216768511841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (111705337207388322619897291483419761757209281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P07AtanP1 * (q11EdgeS002G030082P07AtanDown ^ 2)) = N3.frac (111705337207388322619897291483419761757209281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111705337207388322619897291483419761757209281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (111705337207388322619897291483419761757209281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P07AtanP1 * (q11EdgeS002G030082P07AtanDown ^ 2)) = q11EdgeS002G030082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P07AtanDown ^ 2) 1 q11EdgeS002G030082P07AtanP1 q11EdgeS002G030082P07AtanP2 q11EdgeS002G030082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5efe1ab49328a983 : q11EdgeS002G030082P07AtanP3 = N3.frac (1180622038500980924805889925054113840344447345795097345995563596321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P07AtanP3_exact : (q11EdgeS002G030082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G030082P07AtanP3 = N3.frac (1180622038500980924805889925054113840344447345795097345995563596321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5efe1ab49328a983
  have hBridge2 : q11EdgeS002G030082P07AtanP2 = N3.frac (111705337207388322619897291483419761757209281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_002c638c5b827903
  have hBridge3 : q11EdgeS002G030082P07AtanDown = N3.frac (-102806004529) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102806004529 : Int) * (-102806004529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10569074567216768511841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P07AtanDown ^ 2) = (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) := pow_two q11EdgeS002G030082P07AtanDown
  have hBridge10 : (q11EdgeS002G030082P07AtanDown ^ 2) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111705337207388322619897291483419761757209281 : Int) * (10569074567216768511841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1180622038500980924805889925054113840344447345795097345995563596321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P07AtanP2 * (q11EdgeS002G030082P07AtanDown ^ 2)) = N3.frac (1180622038500980924805889925054113840344447345795097345995563596321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1180622038500980924805889925054113840344447345795097345995563596321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1180622038500980924805889925054113840344447345795097345995563596321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P07AtanP2 * (q11EdgeS002G030082P07AtanDown ^ 2)) = q11EdgeS002G030082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P07AtanDown ^ 2) 2 q11EdgeS002G030082P07AtanP2 q11EdgeS002G030082P07AtanP3 q11EdgeS002G030082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5977c8a3458bdd8f : q11EdgeS002G030082P07AtanP4 = N3.frac (12478082360616333979250616060179871369552832240680085070846496081312522869369577232536961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P07AtanP4_exact : (q11EdgeS002G030082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G030082P07AtanP4 = N3.frac (12478082360616333979250616060179871369552832240680085070846496081312522869369577232536961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5977c8a3458bdd8f
  have hBridge2 : q11EdgeS002G030082P07AtanP3 = N3.frac (1180622038500980924805889925054113840344447345795097345995563596321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5efe1ab49328a983
  have hBridge3 : q11EdgeS002G030082P07AtanDown = N3.frac (-102806004529) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102806004529 : Int) * (-102806004529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10569074567216768511841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P07AtanDown ^ 2) = (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) := pow_two q11EdgeS002G030082P07AtanDown
  have hBridge10 : (q11EdgeS002G030082P07AtanDown ^ 2) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1180622038500980924805889925054113840344447345795097345995563596321 : Int) * (10569074567216768511841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12478082360616333979250616060179871369552832240680085070846496081312522869369577232536961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P07AtanP3 * (q11EdgeS002G030082P07AtanDown ^ 2)) = N3.frac (12478082360616333979250616060179871369552832240680085070846496081312522869369577232536961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12478082360616333979250616060179871369552832240680085070846496081312522869369577232536961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12478082360616333979250616060179871369552832240680085070846496081312522869369577232536961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P07AtanP3 * (q11EdgeS002G030082P07AtanDown ^ 2)) = q11EdgeS002G030082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P07AtanDown ^ 2) 3 q11EdgeS002G030082P07AtanP3 q11EdgeS002G030082P07AtanP4 q11EdgeS002G030082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_634330f8b6ac7e50 : q11EdgeS002G030082P07AtanP5 = N3.frac (131881782925226273248815826944968017753019942613350279908119042476638025446955215764379161891107239240998655201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P07AtanP5_exact : (q11EdgeS002G030082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G030082P07AtanP5 = N3.frac (131881782925226273248815826944968017753019942613350279908119042476638025446955215764379161891107239240998655201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_634330f8b6ac7e50
  have hBridge2 : q11EdgeS002G030082P07AtanP4 = N3.frac (12478082360616333979250616060179871369552832240680085070846496081312522869369577232536961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5977c8a3458bdd8f
  have hBridge3 : q11EdgeS002G030082P07AtanDown = N3.frac (-102806004529) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102806004529 : Int) * (-102806004529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10569074567216768511841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P07AtanDown ^ 2) = (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) := pow_two q11EdgeS002G030082P07AtanDown
  have hBridge10 : (q11EdgeS002G030082P07AtanDown ^ 2) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12478082360616333979250616060179871369552832240680085070846496081312522869369577232536961 : Int) * (10569074567216768511841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (131881782925226273248815826944968017753019942613350279908119042476638025446955215764379161891107239240998655201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P07AtanP4 * (q11EdgeS002G030082P07AtanDown ^ 2)) = N3.frac (131881782925226273248815826944968017753019942613350279908119042476638025446955215764379161891107239240998655201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131881782925226273248815826944968017753019942613350279908119042476638025446955215764379161891107239240998655201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (131881782925226273248815826944968017753019942613350279908119042476638025446955215764379161891107239240998655201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P07AtanP4 * (q11EdgeS002G030082P07AtanDown ^ 2)) = q11EdgeS002G030082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P07AtanDown ^ 2) 4 q11EdgeS002G030082P07AtanP4 q11EdgeS002G030082P07AtanP5 q11EdgeS002G030082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3fb20a3d7b39cb41 : q11EdgeS002G030082P07AtanP6 = N3.frac (1393868397794211685137890922461475020184196069530221759683123229283171413467647870308266435493894679952029405908104609809603044735041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P07AtanP6_exact : (q11EdgeS002G030082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G030082P07AtanP6 = N3.frac (1393868397794211685137890922461475020184196069530221759683123229283171413467647870308266435493894679952029405908104609809603044735041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3fb20a3d7b39cb41
  have hBridge2 : q11EdgeS002G030082P07AtanP5 = N3.frac (131881782925226273248815826944968017753019942613350279908119042476638025446955215764379161891107239240998655201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_634330f8b6ac7e50
  have hBridge3 : q11EdgeS002G030082P07AtanDown = N3.frac (-102806004529) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102806004529 : Int) * (-102806004529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10569074567216768511841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P07AtanDown ^ 2) = (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanDown) := pow_two q11EdgeS002G030082P07AtanDown
  have hBridge10 : (q11EdgeS002G030082P07AtanDown ^ 2) = N3.frac (10569074567216768511841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131881782925226273248815826944968017753019942613350279908119042476638025446955215764379161891107239240998655201 : Int) * (10569074567216768511841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1393868397794211685137890922461475020184196069530221759683123229283171413467647870308266435493894679952029405908104609809603044735041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P07AtanP5 * (q11EdgeS002G030082P07AtanDown ^ 2)) = N3.frac (1393868397794211685137890922461475020184196069530221759683123229283171413467647870308266435493894679952029405908104609809603044735041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1393868397794211685137890922461475020184196069530221759683123229283171413467647870308266435493894679952029405908104609809603044735041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1393868397794211685137890922461475020184196069530221759683123229283171413467647870308266435493894679952029405908104609809603044735041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P07AtanP5 * (q11EdgeS002G030082P07AtanDown ^ 2)) = q11EdgeS002G030082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P07AtanDown ^ 2) 5 q11EdgeS002G030082P07AtanP5 q11EdgeS002G030082P07AtanP6 q11EdgeS002G030082P07AtanP5_exact hBridge19
def q11EdgeS002G030082P07AtanSeries : QI := ⟨((-14414585175416307774651104256075849457960818621508917919483921916270876784328119982895369061263916961347628484006473457741294648707716352837141102262757589555321 : Rat) / (45045 * 2 ^ 520)), ((-14414585175274695555779262306431487374543168354312413493732737539298926541493735275697740601219447043247644366687443402058527635991004828401545632345604313802631 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G030082P07AtanShifted : QI := ⟨((2237525480068018719202850447160688538505293400834710229440629334105273224195834286272322894860838655121812790390186820907399061315042266798304575999521293440280794306196253399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2237525480081523912835078035837612805132510692541856471889730409284078140100886310514403702808056342248720598344271720438927469848457181853186399526533213603743184929705973033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G030082P07AtanPositive : QI := ⟨((20923847498378973017137890592027785651796922121390070085998051917388539014083815342094202244891831009237956227653581373971301745611274913553917372452081730539741734802440039127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20923847498392478210843843120671050773691511478044015930352952313049348856710004796174228226268572979027222486262076449882260999487952800308104291639648354468247717188581479721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G030082P07AtanValue : QI := ⟨((1560259908843 : Rat) / 1099511627776), ((1560259908845 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8c4e6b498a7cfb41 : q11EdgeS002G030082P07AtanSeries.lo = N3.frac (-14414585175416307774651104256075849457960818621508917919483921916270876784328119982895369061263916961347628484006473457741294648707716352837141102262757589555321) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77b3214bd17bc555 : q11EdgeS002G030082P07AtanSeries.hi = N3.frac (-14414585175274695555779262306431487374543168354312413493732737539298926541493735275697740601219447043247644366687443402058527635991004828401545632345604313802631) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P07AtanSeries_exact : atser q11EdgeS002G030082P07AtanRatio = q11EdgeS002G030082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082P07AtanRatio q11EdgeS002G030082P07AtanDown q11EdgeS002G030082P07AtanUp q11EdgeS002G030082P07AtanH0 q11EdgeS002G030082P07AtanP6 q11EdgeS002G030082P07AtanSeries
    q11EdgeS002G030082P07AtanDown_exact q11EdgeS002G030082P07AtanUp_exact q11EdgeS002G030082P07AtanH0_exact q11EdgeS002G030082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P07AtanDown = N3.frac (-102806004529) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G030082P07AtanUp = N3.frac (-6425375283) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G030082P07AtanH0 = N3.frac (8921557159806387929764219405720211138740760096127214840152959462224754356573547672333775432217196117607959987157319639846693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9eef1f13b200d5a0
  have hBridge7 : q11EdgeS002G030082P07AtanP6 = N3.frac (1393868397794211685137890922461475020184196069530221759683123229283171413467647870308266435493894679952029405908104609809603044735041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3fb20a3d7b39cb41
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-102806004529 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102806004528 rfl
  have hBridge11 : q11EdgeS002G030082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-102806004529 : Int) * (8921557159806387929764219405720211138740760096127214840152959462224754356573547672333775432217196117607959987157319639846693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-917189645776787894270471274126621714836218829799356924216921161526231500797812622923543525084189996578485151086146184729579769423672597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanH0) = N3.frac (-917189645776787894270471274126621714836218829799356924216921161526231500797812622923543525084189996578485151086146184729579769423672597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G030082P07AtanDown) = N3.frac (102806004529) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-102806004529) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (102806004529 : Int) * (1393868397794211685137890922461475020184196069530221759683123229283171413467647870308266435493894679952029405908104609809603044735041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (143298040816461700112270736164082388753076827538347977128357516314550825756438338549888843793524022818997340606529781873891828444722814651000689 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G030082P07AtanDown) * q11EdgeS002G030082P07AtanP6) = N3.frac (143298040816461700112270736164082388753076827538347977128357516314550825756438338549888843793524022818997340606529781873891828444722814651000689) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (143298040816461700112270736164082388753076827538347977128357516314550825756438338549888843793524022818997340606529781873891828444722814651000689 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (143298040816461700112270736164082388753076827538347977128357516314550825756438338549888843793524022818997340606529781873891828444722814651000689 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G030082P07AtanDown) * q11EdgeS002G030082P07AtanP6) / (13 : Rat)) = N3.frac (143298040816461700112270736164082388753076827538347977128357516314550825756438338549888843793524022818997340606529781873891828444722814651000689) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-917189645776787894270471274126621714836218829799356924216921161526231500797812622923543525084189996578485151086146184729579769423672597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (143298040816461700112270736164082388753076827538347977128357516314550825756438338549888843793524022818997340606529781873891828444722814651000689 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14414585175416307774651104256075849457960818621508917919483921916270876784328119982895369061263916961347628484006473457741294648707716352837141102262757589555321 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanH0) - (((-q11EdgeS002G030082P07AtanDown) * q11EdgeS002G030082P07AtanP6) / (13 : Rat))) = N3.frac (-14414585175416307774651104256075849457960818621508917919483921916270876784328119982895369061263916961347628484006473457741294648707716352837141102262757589555321) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-917189645776787894270471274126621714836218829799356924216921161526231500797812622923543525084189996578485151086146184729579769423672597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (143298040816461700112270736164082388753076827538347977128357516314550825756438338549888843793524022818997340606529781873891828444722814651000689 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14414585175415314719228246176494071421759201530554859097069081164789377266740060145672876943577766231660139362528337806170891397319330282466019173157226154780551 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanH0) + (((-q11EdgeS002G030082P07AtanDown) * q11EdgeS002G030082P07AtanP6) / (13 : Rat))) = N3.frac (-14414585175415314719228246176494071421759201530554859097069081164789377266740060145672876943577766231660139362528337806170891397319330282466019173157226154780551) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-6425375283 : Int) * 1099511627776 - (-102806004529 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G030082P07AtanUp - q11EdgeS002G030082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-14414585175415314719228246176494071421759201530554859097069081164789377266740060145672876943577766231660139362528337806170891397319330282466019173157226154780551 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14414585175274695555779262306431487374543168354312413493732737539298926541493735275697740601219447043247644366687443402058527635991004828401545632345604313802631 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanH0) + (((-q11EdgeS002G030082P07AtanDown) * q11EdgeS002G030082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P07AtanUp - q11EdgeS002G030082P07AtanDown)) = N3.frac (-14414585175274695555779262306431487374543168354312413493732737539298926541493735275697740601219447043247644366687443402058527635991004828401545632345604313802631) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G030082P07AtanSeries.lo = N3.frac (-14414585175416307774651104256075849457960818621508917919483921916270876784328119982895369061263916961347628484006473457741294648707716352837141102262757589555321) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c4e6b498a7cfb41
  have hBridge53 : q11EdgeS002G030082P07AtanSeries.hi = N3.frac (-14414585175274695555779262306431487374543168354312413493732737539298926541493735275697740601219447043247644366687443402058527635991004828401545632345604313802631) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77b3214bd17bc555
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-14414585175416307774651104256075849457960818621508917919483921916270876784328119982895369061263916961347628484006473457741294648707716352837141102262757589555321 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14414585175416307774651104256075849457960818621508917919483921916270876784328119982895369061263916961347628484006473457741294648707716352837141102262757589555321 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanH0) - (((-q11EdgeS002G030082P07AtanDown) * q11EdgeS002G030082P07AtanP6) / (13 : Rat))) = q11EdgeS002G030082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-14414585175274695555779262306431487374543168354312413493732737539298926541493735275697740601219447043247644366687443402058527635991004828401545632345604313802631 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14414585175274695555779262306431487374543168354312413493732737539298926541493735275697740601219447043247644366687443402058527635991004828401545632345604313802631 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G030082P07AtanDown * q11EdgeS002G030082P07AtanH0) + (((-q11EdgeS002G030082P07AtanDown) * q11EdgeS002G030082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P07AtanUp - q11EdgeS002G030082P07AtanDown)) = q11EdgeS002G030082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d5cb1f83879f0b70 : q11EdgeS002G030082P07AtanShifted.lo = N3.frac (2237525480068018719202850447160688538505293400834710229440629334105273224195834286272322894860838655121812790390186820907399061315042266798304575999521293440280794306196253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a95e9977c298d12 : q11EdgeS002G030082P07AtanShifted.hi = N3.frac (2237525480081523912835078035837612805132510692541856471889730409284078140100886310514403702808056342248720598344271720438927469848457181853186399526533213603743184929705973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P07AtanShifted_exact : atanS q11EdgeS002G030082P07AtanReduced = q11EdgeS002G030082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082P07AtanReduced q11EdgeS002G030082P07AtanRatio q11EdgeS002G030082P07AtanIndex q11EdgeS002G030082P07AtanSeries q11EdgeS002G030082P07AtanShifted
    q11EdgeS002G030082P07AtanIndex_exact q11EdgeS002G030082P07AtanRatio_exact q11EdgeS002G030082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G030082P07AtanSeries.lo = N3.frac (-14414585175416307774651104256075849457960818621508917919483921916270876784328119982895369061263916961347628484006473457741294648707716352837141102262757589555321) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c4e6b498a7cfb41
  have hBridge9 : q11EdgeS002G030082P07AtanSeries.hi = N3.frac (-14414585175274695555779262306431487374543168354312413493732737539298926541493735275697740601219447043247644366687443402058527635991004828401545632345604313802631) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77b3214bd17bc555
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14414585175416307774651104256075849457960818621508917919483921916270876784328119982895369061263916961347628484006473457741294648707716352837141102262757589555321 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2237525480068018719202850447160688538505293400834710229440629334105273224195834286272322894860838655121812790390186820907399061315042266798304575999521293440280794306196253399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G030082P07AtanSeries.lo) = N3.frac (2237525480068018719202850447160688538505293400834710229440629334105273224195834286272322894860838655121812790390186820907399061315042266798304575999521293440280794306196253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14414585175274695555779262306431487374543168354312413493732737539298926541493735275697740601219447043247644366687443402058527635991004828401545632345604313802631 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2237525480081523912835078035837612805132510692541856471889730409284078140100886310514403702808056342248720598344271720438927469848457181853186399526533213603743184929705973033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G030082P07AtanSeries.hi) = N3.frac (2237525480081523912835078035837612805132510692541856471889730409284078140100886310514403702808056342248720598344271720438927469848457181853186399526533213603743184929705973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G030082P07AtanShifted.lo = N3.frac (2237525480068018719202850447160688538505293400834710229440629334105273224195834286272322894860838655121812790390186820907399061315042266798304575999521293440280794306196253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5cb1f83879f0b70
  have hBridge21 : q11EdgeS002G030082P07AtanShifted.hi = N3.frac (2237525480081523912835078035837612805132510692541856471889730409284078140100886310514403702808056342248720598344271720438927469848457181853186399526533213603743184929705973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a95e9977c298d12
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2237525480068018719202850447160688538505293400834710229440629334105273224195834286272322894860838655121812790390186820907399061315042266798304575999521293440280794306196253399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2237525480068018719202850447160688538505293400834710229440629334105273224195834286272322894860838655121812790390186820907399061315042266798304575999521293440280794306196253399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G030082P07AtanSeries.lo) = q11EdgeS002G030082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2237525480081523912835078035837612805132510692541856471889730409284078140100886310514403702808056342248720598344271720438927469848457181853186399526533213603743184929705973033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2237525480081523912835078035837612805132510692541856471889730409284078140100886310514403702808056342248720598344271720438927469848457181853186399526533213603743184929705973033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G030082P07AtanSeries.hi) = q11EdgeS002G030082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G030082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e5a4b7fe6f1e63a3 : q11EdgeS002G030082P07AtanPositive.lo = N3.frac (20923847498378973017137890592027785651796922121390070085998051917388539014083815342094202244891831009237956227653581373971301745611274913553917372452081730539741734802440039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcff79278d152a44 : q11EdgeS002G030082P07AtanPositive.hi = N3.frac (20923847498392478210843843120671050773691511478044015930352952313049348856710004796174228226268572979027222486262076449882260999487952800308104291639648354468247717188581479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P07AtanPositive_exact : atanP q11EdgeS002G030082P07AtanMagnitude = q11EdgeS002G030082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082P07AtanMagnitude q11EdgeS002G030082P07AtanReduced q11EdgeS002G030082P07AtanShifted q11EdgeS002G030082P07AtanPositive
    q11EdgeS002G030082P07AtanReduced_exact q11EdgeS002G030082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P07AtanMagnitude = N3.frac (49695165128677423307) (7599575035937500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7599575035937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7599575035937499999 rfl
  have hInt7 : (1 : Int) * 7599575035937500000 < (49695165128677423307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42095590092739923306 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082P07AtanShifted.lo = N3.frac (2237525480068018719202850447160688538505293400834710229440629334105273224195834286272322894860838655121812790390186820907399061315042266798304575999521293440280794306196253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5cb1f83879f0b70
  have hBridge24 : q11EdgeS002G030082P07AtanShifted.hi = N3.frac (2237525480081523912835078035837612805132510692541856471889730409284078140100886310514403702808056342248720598344271720438927469848457181853186399526533213603743184929705973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a95e9977c298d12
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2237525480081523912835078035837612805132510692541856471889730409284078140100886310514403702808056342248720598344271720438927469848457181853186399526533213603743184929705973033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20923847498378973017137890592027785651796922121390070085998051917388539014083815342094202244891831009237956227653581373971301745611274913553917372452081730539741734802440039127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P07AtanShifted.hi) = N3.frac (20923847498378973017137890592027785651796922121390070085998051917388539014083815342094202244891831009237956227653581373971301745611274913553917372452081730539741734802440039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2237525480068018719202850447160688538505293400834710229440629334105273224195834286272322894860838655121812790390186820907399061315042266798304575999521293440280794306196253399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20923847498392478210843843120671050773691511478044015930352952313049348856710004796174228226268572979027222486262076449882260999487952800308104291639648354468247717188581479721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P07AtanShifted.lo) = N3.frac (20923847498392478210843843120671050773691511478044015930352952313049348856710004796174228226268572979027222486262076449882260999487952800308104291639648354468247717188581479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082P07AtanPositive.lo = N3.frac (20923847498378973017137890592027785651796922121390070085998051917388539014083815342094202244891831009237956227653581373971301745611274913553917372452081730539741734802440039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5a4b7fe6f1e63a3
  have hBridge46 : q11EdgeS002G030082P07AtanPositive.hi = N3.frac (20923847498392478210843843120671050773691511478044015930352952313049348856710004796174228226268572979027222486262076449882260999487952800308104291639648354468247717188581479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcff79278d152a44
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20923847498378973017137890592027785651796922121390070085998051917388539014083815342094202244891831009237956227653581373971301745611274913553917372452081730539741734802440039127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20923847498378973017137890592027785651796922121390070085998051917388539014083815342094202244891831009237956227653581373971301745611274913553917372452081730539741734802440039127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P07AtanShifted.hi) = q11EdgeS002G030082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20923847498392478210843843120671050773691511478044015930352952313049348856710004796174228226268572979027222486262076449882260999487952800308104291639648354468247717188581479721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20923847498392478210843843120671050773691511478044015930352952313049348856710004796174228226268572979027222486262076449882260999487952800308104291639648354468247717188581479721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P07AtanShifted.lo) = q11EdgeS002G030082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082P07AtanValue_exact : atanI q11EdgeS002G030082P07AtanArgument = q11EdgeS002G030082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082P07AtanArgument q11EdgeS002G030082P07AtanMagnitude q11EdgeS002G030082P07AtanPositive q11EdgeS002G030082P07AtanValue
    q11EdgeS002G030082P07AtanMagnitude_exact q11EdgeS002G030082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P07AtanArgument = N3.frac (49695165128677423307) (7599575035937500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7599575035937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7599575035937499999 rfl
  have hInt7 : (0 : Int) * 7599575035937500000 ≤ (49695165128677423307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49695165128677423307 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P07AtanPositive.lo = N3.frac (20923847498378973017137890592027785651796922121390070085998051917388539014083815342094202244891831009237956227653581373971301745611274913553917372452081730539741734802440039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5a4b7fe6f1e63a3
  have hBridge10 : q11EdgeS002G030082P07AtanPositive.hi = N3.frac (20923847498392478210843843120671050773691511478044015930352952313049348856710004796174228226268572979027222486262076449882260999487952800308104291639648354468247717188581479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcff79278d152a44
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1560259908843 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20923847498378973017137890592027785651796922121390070085998051917388539014083815342094202244891831009237956227653581373971301745611274913553917372452081730539741734802440039127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11724077857145140275822427801823611415429070538686137207301498905501405757326289925023395271873638090442627984249107470227750887944700629178316339579956035272957197164899991552 rfl
  have hInt13 : (20923847498378973017137890592027785651796922121390070085998051917388539014083815342094202244891831009237956227653581373971301745611274913553917372452081730539741734802440039127 : Int) * 1099511627776 < ((1560259908843 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3020910136123030777651985187536308965730793557714848136925987062087628928578566607448294859008397185443541084403486869633268244166240123830402012946388156727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G030082P07AtanPositive.lo) = N3.frac (1560259908843) 1099511627776 := root129_rdn_cert (1560259908843 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1560259908845 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20923847498392478210843843120671050773691511478044015930352952313049348856710004796174228226268572979027222486262076449882260999487952800308104291639648354468247717188581479721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11828207378939023891487713806310691655933818502292426538437490174236328415115604744465129851524362509856252532136008397923273384153608575457544123134056384413317128443444330495 rfl
  have hInt17 : (20923847498392478210843843120671050773691511478044015930352952313049348856710004796174228226268572979027222486262076449882260999487952800308104291639648354468247717188581479721 : Int) * 1099511627776 ≤ (1560259908845 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2916780614329147161986699183049228725226045594108558805789995793352706270789251788006560279357672766029916536516585941937745747957332177551174229392287807586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G030082P07AtanPositive.hi) = N3.frac (1560259908845) 1099511627776 := root129_rup_cert (1560259908845 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082P07AtanValue.lo = N3.frac (1560259908843) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G030082P07AtanValue.hi = N3.frac (1560259908845) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1560259908843 : Int) * 1099511627776 = (1560259908843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082P07AtanPositive.lo) = q11EdgeS002G030082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1560259908845 : Int) * 1099511627776 = (1560259908845 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082P07AtanPositive.hi) = q11EdgeS002G030082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082P07 : EV := ⟨⟨((-46687217681 : Rat) / 68719476736), ((-186748870723 : Rat) / 274877906944)⟩, ⟨((269502778829 : Rat) / 1099511627776), ((539005557661 : Rat) / 2199023255552)⟩, ⟨((1560259908843 : Rat) / 1099511627776), ((1560259908845 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G030082P07AtU_exact : edge q11EdgeS002G030082P07U q11EdgeS002G030082Y = q11EdgeS002G030082P07 := by
  refine q11Edge082_exact q11EdgeS002G030082P07U q11EdgeS002G030082Y q11EdgeS002G030082P07LogArgument q11EdgeS002G030082P07AtanArgument q11EdgeS002G030082P07LogValue q11EdgeS002G030082P07AtanValue q11EdgeS002G030082P07
    q11EdgeS002G030082P07LogArgument_exact q11EdgeS002G030082P07AtanArgument_exact q11EdgeS002G030082P07LogValue_exact q11EdgeS002G030082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P07U = N3.frac (49695165128677423307) (39344434105491355625) := rfl
  have hBridge5 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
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
  have hInt17 : 0 < (39344434105491355625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39344434105491355624 rfl
  have hInt18 : (0 : Int) * 39344434105491355625 ≤ (49695165128677423307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49695165128677423307 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082P07LogValue.lo = N3.frac (269502778829) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G030082P07LogValue.hi = N3.frac (539005557661) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (269502778829 : Int) * (1099511627776 : Int) = (269502778829 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P07LogValue.lo) = N3.frac (269502778829) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (539005557661 : Int) * (2199023255552 : Int) = (539005557661 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P07LogValue.hi) = N3.frac (539005557661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082P07AtanValue.lo = N3.frac (1560259908843) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G030082P07AtanValue.hi = N3.frac (1560259908845) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((269502778829 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-830008848947 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P07LogValue.lo) - (1 : Rat)) = N3.frac (-830008848947) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39344434105491355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43259662787254370923540643840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49695165128677423307 : Int) * (-830008848947 : Int) * (43259662787254370923540643840000 : Int) = (-41247426806684641259508940207729 : Int) * 39344434105491355625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P07LogValue.lo) - (1 : Rat))) = N3.frac (-41247426806684641259508940207729) (43259662787254370923540643840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (1560259908843 : Int) * (2162983139362718546177032192 : Int) = (592865612640869109952265625 : Int) * 62951094568786169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082P07AtanValue.lo) = N3.frac (592865612640869109952265625) (2162983139362718546177032192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43259662787254370923540643840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43259662787254370923540643840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-41247426806684641259508940207729 : Int) * 2162983139362718546177032192 + (592865612640869109952265625 : Int) * 43259662787254370923540643840000) * (43259662787254370923540643840000 : Int) = (-29390114553867259060463627707729 : Int) * 43259662787254370923540643840000 * 2162983139362718546177032192 := rfl
  have hBridge57 : ((q11EdgeS002G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P07AtanValue.lo)) = N3.frac (-29390114553867259060463627707729) (43259662787254370923540643840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((539005557661 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1660017697891 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1660017697891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39344434105491355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86519325574508741847081287680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (49695165128677423307 : Int) * (-1660017697891 : Int) * (86519325574508741847081287680000 : Int) = (-82494853613220197023631848145537 : Int) * 39344434105491355625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P07LogValue.hi) - (1 : Rat))) = N3.frac (-82494853613220197023631848145537) (86519325574508741847081287680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (1560259908845 : Int) * (2162983139362718546177032192 : Int) = (592865612641629067455859375 : Int) * 62951094568786169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082P07AtanValue.hi) = N3.frac (592865612641629067455859375) (2162983139362718546177032192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86519325574508741847081287680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86519325574508741847081287680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-82494853613220197023631848145537 : Int) * 2162983139362718546177032192 + (592865612641629067455859375 : Int) * 86519325574508741847081287680000) * (86519325574508741847081287680000 : Int) = (-58780229107555034325397473145537 : Int) * 86519325574508741847081287680000 * 2162983139362718546177032192 := rfl
  have hBridge77 : ((q11EdgeS002G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P07AtanValue.hi)) = N3.frac (-58780229107555034325397473145537) (86519325574508741847081287680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43259662787254370923540643840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-746995482896 : Int) * 43259662787254370923540643840000 ≤ (-29390114553867259060463627707729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37502076615097033176379394359296 rfl
  have hInt80 : (-29390114553867259060463627707729 : Int) * 1099511627776 < ((-746995482896 : Int)+1) * 43259662787254370923540643840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5757586172157337747161249480703 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P07AtanValue.lo))) = N3.frac (-746995482896) 1099511627776 := root129_rdn_cert (-746995482896 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86519325574508741847081287680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-746995482892 : Int)-1) * 86519325574508741847081287680000 < (-58780229107555034325397473145537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12790696689033496699217838604287 rfl
  have hInt84 : (-58780229107555034325397473145537 : Int) * 1099511627776 ≤ (-746995482892 : Int) * 86519325574508741847081287680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73728628885475245147863449075712 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P07AtanValue.hi))) = N3.frac (-746995482892) 1099511627776 := root129_rup_cert (-746995482892 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082P07.g.lo = N3.frac (-46687217681) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-746995482896 : Int) * 68719476736 = (-46687217681 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P07AtanValue.lo))) = q11EdgeS002G030082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082P07.g.hi = N3.frac (-186748870723) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-746995482892 : Int) * 274877906944 = (-186748870723 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P07AtanValue.hi))) = q11EdgeS002G030082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082P07.l.lo = N3.frac (269502778829) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (269502778829 : Int) * 1099511627776 = (269502778829 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P07LogValue.lo) = q11EdgeS002G030082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082P07.l.hi = N3.frac (539005557661) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (539005557661 : Int) * 2199023255552 = (539005557661 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P07LogValue.hi) = q11EdgeS002G030082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082P07.a.lo = N3.frac (1560259908843) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1560259908843 : Int) * 1099511627776 = (1560259908843 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G030082P07AtanValue.lo = q11EdgeS002G030082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082P07.a.hi = N3.frac (1560259908845) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1560259908845 : Int) * 1099511627776 = (1560259908845 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G030082P07AtanValue.hi = q11EdgeS002G030082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082P07_exact : edge (q11EdgeS002G030082X - pinnedEdge 7) q11EdgeS002G030082Y = q11EdgeS002G030082P07 := by
  rw [q11EdgeS002G030082P07U_exact]
  exact q11EdgeS002G030082P07AtU_exact

end Li2Lean.P0.Q11Data
end
