/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G022.Coordinates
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
def q11EdgeS002G022082P01U : Rat := ((5070351374823713232607 : Rat) / 2515515280229030402500)
def q11EdgeS002G022082P01LogArgument : Rat := ((25911872266799364752515896593607873688016449 : Rat) / 6327817125065737354199055325269312006250000)
def q11EdgeS002G022082P01AtanArgument : Rat := ((5070351374823713232607 : Rat) / 451009093725000000000)
theorem q11EdgeS002G022082P01U_exact : q11EdgeS002G022082X - pinnedEdge 1 = q11EdgeS002G022082P01U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027339209819199267089 : Int) * 32 - (12 : Int) * 5031030560458060805000) * (2515515280229030402500 : Int) = (5070351374823713232607 : Int) * 5031030560458060805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G022082X - pinnedEdge 1) = N3.frac (5070351374823713232607) (2515515280229030402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G022082P01U = N3.frac (5070351374823713232607) (2515515280229030402500) := rfl
  have hInt9 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5070351374823713232607 : Int) * 2515515280229030402500 = (5070351374823713232607 : Int) * 2515515280229030402500 := rfl
  have hBridge12 : (q11EdgeS002G022082X - pinnedEdge 1) = q11EdgeS002G022082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G022082P01LogArgument_exact : q11EdgeS002G022082P01U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082P01LogArgument := by
  have hBridge1 : q11EdgeS002G022082P01U = N3.frac (5070351374823713232607) (2515515280229030402500) := rfl
  have hInt2 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5070351374823713232607 : Int) * (5070351374823713232607 : Int) * (6327817125065737354199055325269312006250000 : Int) = (25708463064176718918140271593607873688016449 : Int) * 2515515280229030402500 * 2515515280229030402500 := rfl
  have hBridge6 : (q11EdgeS002G022082P01U * q11EdgeS002G022082P01U) = N3.frac (25708463064176718918140271593607873688016449) (6327817125065737354199055325269312006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P01U ^ 2) = (q11EdgeS002G022082P01U * q11EdgeS002G022082P01U) := pow_two q11EdgeS002G022082P01U
  have hBridge8 : (q11EdgeS002G022082P01U ^ 2) = N3.frac (25708463064176718918140271593607873688016449) (6327817125065737354199055325269312006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt10 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180403637490000000 : Int) * (180403637490000000 : Int) * (1012450740010517976671848852043089921 : Int) = (32545472419623333500100000000000000 : Int) * 1006206112091612161 * 1006206112091612161 := rfl
  have hBridge14 : (q11EdgeS002G022082Y * q11EdgeS002G022082Y) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G022082Y ^ 2) = (q11EdgeS002G022082Y * q11EdgeS002G022082Y) := pow_two q11EdgeS002G022082Y
  have hBridge16 : (q11EdgeS002G022082Y ^ 2) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := hBridge15.trans hBridge14
  have hInt17 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25708463064176718918140271593607873688016449 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 6327817125065737354199055325269312006250000) * (6327817125065737354199055325269312006250000 : Int) = (25911872266799364752515896593607873688016449 : Int) * 6327817125065737354199055325269312006250000 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082P01U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (25911872266799364752515896593607873688016449) (6327817125065737354199055325269312006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082P01LogArgument = N3.frac (25911872266799364752515896593607873688016449) (6327817125065737354199055325269312006250000) := rfl
  have hInt23 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25911872266799364752515896593607873688016449 : Int) * 6327817125065737354199055325269312006250000 = (25911872266799364752515896593607873688016449 : Int) * 6327817125065737354199055325269312006250000 := rfl
  have hBridge26 : ((q11EdgeS002G022082P01U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082P01AtanArgument_exact : q11EdgeS002G022082P01U / q11EdgeS002G022082Y = q11EdgeS002G022082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G022082P01U = N3.frac (5070351374823713232607) (2515515280229030402500) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (451009093725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5070351374823713232607 : Int) * 1006206112091612161 * (451009093725000000000 : Int) = (5070351374823713232607 : Int) * 2515515280229030402500 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082P01U / q11EdgeS002G022082Y) = N3.frac (5070351374823713232607) (451009093725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082P01AtanArgument = N3.frac (5070351374823713232607) (451009093725000000000) := rfl
  have hInt10 : (451009093725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (451009093725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5070351374823713232607 : Int) * 451009093725000000000 = (5070351374823713232607 : Int) * 451009093725000000000 := rfl
  have hBridge13 : (q11EdgeS002G022082P01U / q11EdgeS002G022082Y) = q11EdgeS002G022082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082P01LogK : Int := 2
def q11EdgeS002G022082P01LogDown : Rat := ((281400405263 : Rat) / 274877906944)
def q11EdgeS002G022082P01LogUp : Rat := ((1125601621053 : Rat) / 1099511627776)
def q11EdgeS002G022082P01LogY : Rat := ((6522498319 : Rat) / 556278312207)
theorem q11EdgeS002G022082P01LogK_exact : logRed q11EdgeS002G022082P01LogArgument = q11EdgeS002G022082P01LogK := by
  have hBridge1 : q11EdgeS002G022082P01LogArgument = N3.frac (25911872266799364752515896593607873688016449) (6327817125065737354199055325269312006250000) := rfl
  have hInt2 : (6327817125065737354199055325269312006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-978204741537255311335883526334999044743951 : Int) * 25911872266799364752515896593607873688016449 + (4005665115239487056480157446635878854743725 : Int) * 6327817125065737354199055325269312006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082P01LogArgument.num = (25911872266799364752515896593607873688016449 : Int) ∧ q11EdgeS002G022082P01LogArgument.den = (6327817125065737354199055325269312006250000 : Nat) := N3.canonical hInt2 (-978204741537255311335883526334999044743951) (4005665115239487056480157446635878854743725) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25911872266799364752515896593607873688016449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25911872266799364752515896593607873688016449 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25911872266799364752515896593607873688016449 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6327817125065737354199055325269312006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6327817125065737354199055325269312006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6327817125065737354199055325269312006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25911872266799364752515896593607873688016449 : Int) * 1 * (25311268500262949416796221301077248025000000 : Int) = (25911872266799364752515896593607873688016449 : Int) * 6327817125065737354199055325269312006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G022082P01LogArgument / pow2z (2 : Int)) = N3.frac (25911872266799364752515896593607873688016449) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25911872266799364752515896593607873688016449 : Int) * 3 ≤ (4 : Int) * 25311268500262949416796221301077248025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23509457200653703409637195423485371035950653 rfl
  have hBridge42 : (q11EdgeS002G022082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt45 : (2 : Int) * 25311268500262949416796221301077248025000000 ≤ (25911872266799364752515896593607873688016449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27113079799872195423955247178669125014049347 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G022082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G022082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25911872266799364752515896593607873688016449 : Int) - (Nat.log2 6327817125065737354199055325269312006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G022082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G022082P01LogDown_exact : rdn (q11EdgeS002G022082P01LogArgument / pow2z q11EdgeS002G022082P01LogK) = q11EdgeS002G022082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G022082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P01LogArgument = N3.frac (25911872266799364752515896593607873688016449) (6327817125065737354199055325269312006250000) := rfl
  have hInt10 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25911872266799364752515896593607873688016449 : Int) * 1 * (25311268500262949416796221301077248025000000 : Int) = (25911872266799364752515896593607873688016449 : Int) * 6327817125065737354199055325269312006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P01LogArgument / pow2z q11EdgeS002G022082P01LogK) = N3.frac (25911872266799364752515896593607873688016449) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25311268500262949416796221301077248025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1125601621052 : Int) * 25311268500262949416796221301077248025000000 ≤ (25911872266799364752515896593607873688016449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13959748841008162113203824546100802353287424 rfl
  have hInt18 : (25911872266799364752515896593607873688016449 : Int) * 1099511627776 < ((1125601621052 : Int)+1) * 25311268500262949416796221301077248025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11351519659254787303592396754976445671712575 rfl
  have hBridge19 : (rdn (q11EdgeS002G022082P01LogArgument / pow2z q11EdgeS002G022082P01LogK)) = N3.frac (1125601621052) 1099511627776 := root129_rdn_cert (1125601621052 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P01LogDown = N3.frac (281400405263) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125601621052 : Int) * 274877906944 = (281400405263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G022082P01LogArgument / pow2z q11EdgeS002G022082P01LogK)) = q11EdgeS002G022082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P01LogUp_exact : rup (q11EdgeS002G022082P01LogArgument / pow2z q11EdgeS002G022082P01LogK) = q11EdgeS002G022082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G022082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P01LogArgument = N3.frac (25911872266799364752515896593607873688016449) (6327817125065737354199055325269312006250000) := rfl
  have hInt10 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25911872266799364752515896593607873688016449 : Int) * 1 * (25311268500262949416796221301077248025000000 : Int) = (25911872266799364752515896593607873688016449 : Int) * 6327817125065737354199055325269312006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P01LogArgument / pow2z q11EdgeS002G022082P01LogK) = N3.frac (25911872266799364752515896593607873688016449) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25311268500262949416796221301077248025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1125601621053 : Int)-1) * 25311268500262949416796221301077248025000000 < (25911872266799364752515896593607873688016449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13959748841008162113203824546100802353287423 rfl
  have hInt18 : (25911872266799364752515896593607873688016449 : Int) * 1099511627776 ≤ (1125601621053 : Int) * 25311268500262949416796221301077248025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11351519659254787303592396754976445671712576 rfl
  have hBridge19 : (rup (q11EdgeS002G022082P01LogArgument / pow2z q11EdgeS002G022082P01LogK)) = N3.frac (1125601621053) 1099511627776 := root129_rup_cert (1125601621053 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P01LogUp = N3.frac (1125601621053) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125601621053 : Int) * 1099511627776 = (1125601621053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G022082P01LogArgument / pow2z q11EdgeS002G022082P01LogK)) = q11EdgeS002G022082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P01LogY_exact : logCoordinate q11EdgeS002G022082P01LogDown = q11EdgeS002G022082P01LogY := by
  have hBridge1 : q11EdgeS002G022082P01LogDown = N3.frac (281400405263) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((281400405263 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (6522498319 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082P01LogDown - (1 : Rat)) = N3.frac (6522498319) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((281400405263 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (556278312207 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082P01LogDown + (1 : Rat)) = N3.frac (556278312207) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6522498319 : Int) * 274877906944 * (556278312207 : Int) = (6522498319 : Int) * 274877906944 * (556278312207 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082P01LogDown - (1 : Rat)) / (q11EdgeS002G022082P01LogDown + (1 : Rat))) = N3.frac (6522498319) (556278312207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082P01LogDown = ((q11EdgeS002G022082P01LogDown - (1 : Rat)) / (q11EdgeS002G022082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082P01LogDown = N3.frac (6522498319) (556278312207) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082P01LogY = N3.frac (6522498319) (556278312207) := rfl
  have hInt23 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6522498319 : Int) * 556278312207 = (6522498319 : Int) * 556278312207 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082P01LogDown = q11EdgeS002G022082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082P01LogH0 : Rat := ((121383430355328281661756889283162448381148948192179874168723684472652938959347533006866828372111424923763796096858590252 : Rat) / 121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985)
def q11EdgeS002G022082P01LogH1 : Rat := ((130758466367081862894987548245511970634751483849208520943765085185243116657557657198947225170547 : Rat) / 392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265)
def q11EdgeS002G022082P01LogH2 : Rat := ((253538336257686438765153873642005437235489869991212527632700433810847072 : Rat) / 1267567191682817825081770869814377769112183013227381946526521006440240985)
def q11EdgeS002G022082P01LogH3 : Rat := ((117048305472892094361833562433989166474774395775 : Rat) / 819250526066377913331697869401362667546966906853)
def q11EdgeS002G022082P01LogH4 : Rat := ((42028198195178351083348 : Rat) / 378211240772283801924371)
def q11EdgeS002G022082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P01LogP1 : Rat := ((42542984321357825761 : Rat) / 309445560631868565210849)
def q11EdgeS002G022082P01LogP2 : Rat := ((1809905514967297782520873825837235229121 : Rat) / 95756554994771444415393257462496935167827300801)
def q11EdgeS002G022082P01LogP3 : Rat := ((76998781946392811207754873246956927225598735769837231186081 : Rat) / 29631440844533403703210228125530908888336745763756980568152439111590049)
def q11EdgeS002G022082P01LogP4 : Rat := ((3275757973109039377464669715031975132542035949112328677378976144531293366432641 : Rat) / 9169317824466688059211432403174818774680370413902557946532916514125647201737092764149335241601)
def q11EdgeS002G022082P01LogP5 : Rat := ((139360520090540752448430603969269117768792701897639082667512925775293099206312909802779772621064801 : Rat) / 2837404694803879685536024426650117108414726537806860180120975170052899932217861484318899866458944918602475358921329249)
def q11EdgeS002G022082P01LogP6 : Rat := ((5928812421228147515979879079367548737188243762609903311448594106181975811356548434181094481788208935321524598048138561 : Rat) / 878022286523082472891573334705426650766918234449218244782811694181835618369402536907074489033870564451358279902001713033078027411361035822401)
theorem q11EdgeS002G022082P01LogH6_exact : hsum (q11EdgeS002G022082P01LogY ^ 2) 6 0 = q11EdgeS002G022082P01LogH6 := by
  have hBridge1 : q11EdgeS002G022082P01LogY = N3.frac (6522498319) (556278312207) := rfl
  have hInt2 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6522498319 : Int) * (6522498319 : Int) * (309445560631868565210849 : Int) = (42542984321357825761 : Int) * 556278312207 * 556278312207 := rfl
  have hBridge6 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) = N3.frac (42542984321357825761) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P01LogY ^ 2) = (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) := pow_two q11EdgeS002G022082P01LogY
  have hBridge8 : (q11EdgeS002G022082P01LogY ^ 2) = N3.frac (42542984321357825761) (309445560631868565210849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082P01LogH5_exact : hsum (q11EdgeS002G022082P01LogY ^ 2) 5 1 = q11EdgeS002G022082P01LogH5 := by
  have hBridge1 : q11EdgeS002G022082P01LogY = N3.frac (6522498319) (556278312207) := rfl
  have hInt2 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6522498319 : Int) * (6522498319 : Int) * (309445560631868565210849 : Int) = (42542984321357825761 : Int) * 556278312207 * 556278312207 := rfl
  have hBridge6 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) = N3.frac (42542984321357825761) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P01LogY ^ 2) = (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) := pow_two q11EdgeS002G022082P01LogY
  have hBridge8 : (q11EdgeS002G022082P01LogY ^ 2) = N3.frac (42542984321357825761) (309445560631868565210849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42542984321357825761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 309445560631868565210849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH6)) = q11EdgeS002G022082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P01LogY ^ 2) 5 0 q11EdgeS002G022082P01LogH6 q11EdgeS002G022082P01LogH5 q11EdgeS002G022082P01LogH6_exact hBridge32
theorem q11EdgeS002G022082P01LogH4_exact : hsum (q11EdgeS002G022082P01LogY ^ 2) 4 2 = q11EdgeS002G022082P01LogH4 := by
  have hBridge1 : q11EdgeS002G022082P01LogY = N3.frac (6522498319) (556278312207) := rfl
  have hInt2 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6522498319 : Int) * (6522498319 : Int) * (309445560631868565210849 : Int) = (42542984321357825761 : Int) * 556278312207 * 556278312207 := rfl
  have hBridge6 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) = N3.frac (42542984321357825761) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P01LogY ^ 2) = (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) := pow_two q11EdgeS002G022082P01LogY
  have hBridge8 : (q11EdgeS002G022082P01LogY ^ 2) = N3.frac (42542984321357825761) (309445560631868565210849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P01LogH4 = N3.frac (42028198195178351083348) (378211240772283801924371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3403901166950554217319339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42542984321357825761 : Int) * (1 : Int) * (3403901166950554217319339 : Int) = (42542984321357825761 : Int) * 309445560631868565210849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH5) = N3.frac (42542984321357825761) (3403901166950554217319339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3403901166950554217319339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (378211240772283801924371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3403901166950554217319339 + (42542984321357825761 : Int) * 9) * (378211240772283801924371 : Int) = (42028198195178351083348 : Int) * 9 * 3403901166950554217319339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH5)) = N3.frac (42028198195178351083348) (378211240772283801924371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (378211240772283801924371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (378211240772283801924371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42028198195178351083348 : Int) * 378211240772283801924371 = (42028198195178351083348 : Int) * 378211240772283801924371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH5)) = q11EdgeS002G022082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P01LogY ^ 2) 4 1 q11EdgeS002G022082P01LogH5 q11EdgeS002G022082P01LogH4 q11EdgeS002G022082P01LogH5_exact hBridge32
theorem q11EdgeS002G022082P01LogH3_exact : hsum (q11EdgeS002G022082P01LogY ^ 2) 3 3 = q11EdgeS002G022082P01LogH3 := by
  have hBridge1 : q11EdgeS002G022082P01LogY = N3.frac (6522498319) (556278312207) := rfl
  have hInt2 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6522498319 : Int) * (6522498319 : Int) * (309445560631868565210849 : Int) = (42542984321357825761 : Int) * 556278312207 * 556278312207 := rfl
  have hBridge6 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) = N3.frac (42542984321357825761) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P01LogY ^ 2) = (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) := pow_two q11EdgeS002G022082P01LogY
  have hBridge8 : (q11EdgeS002G022082P01LogY ^ 2) = N3.frac (42542984321357825761) (309445560631868565210849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P01LogH3 = N3.frac (117048305472892094361833562433989166474774395775) (819250526066377913331697869401362667546966906853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P01LogH4 = N3.frac (42028198195178351083348) (378211240772283801924371) := rfl
  have hInt19 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (378211240772283801924371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117035789438053987618813981343051809649566700979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42542984321357825761 : Int) * (42028198195178351083348 : Int) * (117035789438053987618813981343051809649566700979 : Int) = (1788004976872391859940155848193832172527828 : Int) * 309445560631868565210849 * 378211240772283801924371 := rfl
  have hBridge23 : ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH4) = N3.frac (1788004976872391859940155848193832172527828) (117035789438053987618813981343051809649566700979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117035789438053987618813981343051809649566700979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (819250526066377913331697869401362667546966906853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117035789438053987618813981343051809649566700979 + (1788004976872391859940155848193832172527828 : Int) * 7) * (819250526066377913331697869401362667546966906853 : Int) = (117048305472892094361833562433989166474774395775 : Int) * 7 * 117035789438053987618813981343051809649566700979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH4)) = N3.frac (117048305472892094361833562433989166474774395775) (819250526066377913331697869401362667546966906853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (819250526066377913331697869401362667546966906853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (819250526066377913331697869401362667546966906853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117048305472892094361833562433989166474774395775 : Int) * 819250526066377913331697869401362667546966906853 = (117048305472892094361833562433989166474774395775 : Int) * 819250526066377913331697869401362667546966906853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH4)) = q11EdgeS002G022082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P01LogY ^ 2) 3 2 q11EdgeS002G022082P01LogH4 q11EdgeS002G022082P01LogH3 q11EdgeS002G022082P01LogH4_exact hBridge32
theorem q11EdgeS002G022082P01LogH2_exact : hsum (q11EdgeS002G022082P01LogY ^ 2) 2 4 = q11EdgeS002G022082P01LogH2 := by
  have hBridge1 : q11EdgeS002G022082P01LogY = N3.frac (6522498319) (556278312207) := rfl
  have hInt2 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6522498319 : Int) * (6522498319 : Int) * (309445560631868565210849 : Int) = (42542984321357825761 : Int) * 556278312207 * 556278312207 := rfl
  have hBridge6 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) = N3.frac (42542984321357825761) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P01LogY ^ 2) = (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) := pow_two q11EdgeS002G022082P01LogY
  have hBridge8 : (q11EdgeS002G022082P01LogY ^ 2) = N3.frac (42542984321357825761) (309445560631868565210849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P01LogH2 = N3.frac (253538336257686438765153873642005437235489869991212527632700433810847072) (1267567191682817825081770869814377769112183013227381946526521006440240985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P01LogH3 = N3.frac (117048305472892094361833562433989166474774395775) (819250526066377913331697869401362667546966906853) := rfl
  have hInt19 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (819250526066377913331697869401362667546966906853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (253513438336563565016354173962875553822436602645476389305304201288048197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42542984321357825761 : Int) * (117048305472892094361833562433989166474774395775 : Int) * (253513438336563565016354173962875553822436602645476389305304201288048197 : Int) = (4979584224574749759939935825976682610653469147227665479246504559775 : Int) * 309445560631868565210849 * 819250526066377913331697869401362667546966906853 := rfl
  have hBridge23 : ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH3) = N3.frac (4979584224574749759939935825976682610653469147227665479246504559775) (253513438336563565016354173962875553822436602645476389305304201288048197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (253513438336563565016354173962875553822436602645476389305304201288048197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1267567191682817825081770869814377769112183013227381946526521006440240985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 253513438336563565016354173962875553822436602645476389305304201288048197 + (4979584224574749759939935825976682610653469147227665479246504559775 : Int) * 5) * (1267567191682817825081770869814377769112183013227381946526521006440240985 : Int) = (253538336257686438765153873642005437235489869991212527632700433810847072 : Int) * 5 * 253513438336563565016354173962875553822436602645476389305304201288048197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH3)) = N3.frac (253538336257686438765153873642005437235489869991212527632700433810847072) (1267567191682817825081770869814377769112183013227381946526521006440240985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1267567191682817825081770869814377769112183013227381946526521006440240985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1267567191682817825081770869814377769112183013227381946526521006440240985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (253538336257686438765153873642005437235489869991212527632700433810847072 : Int) * 1267567191682817825081770869814377769112183013227381946526521006440240985 = (253538336257686438765153873642005437235489869991212527632700433810847072 : Int) * 1267567191682817825081770869814377769112183013227381946526521006440240985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH3)) = q11EdgeS002G022082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P01LogY ^ 2) 2 3 q11EdgeS002G022082P01LogH3 q11EdgeS002G022082P01LogH2 q11EdgeS002G022082P01LogH3_exact hBridge32
theorem q11EdgeS002G022082P01LogH1_exact : hsum (q11EdgeS002G022082P01LogY ^ 2) 1 5 = q11EdgeS002G022082P01LogH1 := by
  have hBridge1 : q11EdgeS002G022082P01LogY = N3.frac (6522498319) (556278312207) := rfl
  have hInt2 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6522498319 : Int) * (6522498319 : Int) * (309445560631868565210849 : Int) = (42542984321357825761 : Int) * 556278312207 * 556278312207 := rfl
  have hBridge6 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) = N3.frac (42542984321357825761) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P01LogY ^ 2) = (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) := pow_two q11EdgeS002G022082P01LogY
  have hBridge8 : (q11EdgeS002G022082P01LogY ^ 2) = N3.frac (42542984321357825761) (309445560631868565210849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P01LogH1 = N3.frac (130758466367081862894987548245511970634751483849208520943765085185243116657557657198947225170547) (392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P01LogH2 = N3.frac (253538336257686438765153873642005437235489869991212527632700433810847072) (1267567191682817825081770869814377769112183013227381946526521006440240985) := rfl
  have hInt19 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1267567191682817825081770869814377769112183013227381946526521006440240985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42542984321357825761 : Int) * (253538336257686438765153873642005437235489869991212527632700433810847072 : Int) * (392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265 : Int) = (10786277464273902528234348389554773568424243560935409869794150488517669825038154595593021792 : Int) * 309445560631868565210849 * 1267567191682817825081770869814377769112183013227381946526521006440240985 := rfl
  have hBridge23 : ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH2) = N3.frac (10786277464273902528234348389554773568424243560935409869794150488517669825038154595593021792) (392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265 + (10786277464273902528234348389554773568424243560935409869794150488517669825038154595593021792 : Int) * 3) * (392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265 : Int) = (130758466367081862894987548245511970634751483849208520943765085185243116657557657198947225170547 : Int) * 3 * 392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH2)) = N3.frac (130758466367081862894987548245511970634751483849208520943765085185243116657557657198947225170547) (392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130758466367081862894987548245511970634751483849208520943765085185243116657557657198947225170547 : Int) * 392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265 = (130758466367081862894987548245511970634751483849208520943765085185243116657557657198947225170547 : Int) * 392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH2)) = q11EdgeS002G022082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P01LogY ^ 2) 1 4 q11EdgeS002G022082P01LogH2 q11EdgeS002G022082P01LogH1 q11EdgeS002G022082P01LogH2_exact hBridge32
theorem q11EdgeS002G022082P01LogH0_exact : hsum (q11EdgeS002G022082P01LogY ^ 2) 0 6 = q11EdgeS002G022082P01LogH0 := by
  have hBridge1 : q11EdgeS002G022082P01LogY = N3.frac (6522498319) (556278312207) := rfl
  have hInt2 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6522498319 : Int) * (6522498319 : Int) * (309445560631868565210849 : Int) = (42542984321357825761 : Int) * 556278312207 * 556278312207 := rfl
  have hBridge6 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) = N3.frac (42542984321357825761) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P01LogY ^ 2) = (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) := pow_two q11EdgeS002G022082P01LogY
  have hBridge8 : (q11EdgeS002G022082P01LogY ^ 2) = N3.frac (42542984321357825761) (309445560631868565210849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P01LogH0 = N3.frac (121383430355328281661756889283162448381148948192179874168723684472652938959347533006866828372111424923763796096858590252) (121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P01LogH1 = N3.frac (130758466367081862894987548245511970634751483849208520943765085185243116657557657198947225170547) (392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265) := rfl
  have hInt19 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42542984321357825761 : Int) * (130758466367081862894987548245511970634751483849208520943765085185243116657557657198947225170547 : Int) * (121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985 : Int) = (5562855384539558271399920907438743407868519330855352437524420389997414472347288780556306923225627991239076335061267 : Int) * 309445560631868565210849 * 392243040268852766977377941691367247583549178816942756601685873104263796963197857133054896446265 := rfl
  have hBridge23 : ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH1) = N3.frac (5562855384539558271399920907438743407868519330855352437524420389997414472347288780556306923225627991239076335061267) (121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985 + (5562855384539558271399920907438743407868519330855352437524420389997414472347288780556306923225627991239076335061267 : Int) * 1) * (121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985 : Int) = (121383430355328281661756889283162448381148948192179874168723684472652938959347533006866828372111424923763796096858590252 : Int) * 1 * 121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH1)) = N3.frac (121383430355328281661756889283162448381148948192179874168723684472652938959347533006866828372111424923763796096858590252) (121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (121383430355328281661756889283162448381148948192179874168723684472652938959347533006866828372111424923763796096858590252 : Int) * 121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985 = (121383430355328281661756889283162448381148948192179874168723684472652938959347533006866828372111424923763796096858590252 : Int) * 121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P01LogY ^ 2) * q11EdgeS002G022082P01LogH1)) = q11EdgeS002G022082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P01LogY ^ 2) 0 5 q11EdgeS002G022082P01LogH1 q11EdgeS002G022082P01LogH0 q11EdgeS002G022082P01LogH1_exact hBridge32
theorem q11EdgeS002G022082P01LogP0_exact : (q11EdgeS002G022082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P01LogP0 := by
  have hBridge1 : q11EdgeS002G022082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082P01LogP1_exact : (q11EdgeS002G022082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P01LogP1 := by
  have hBridge1 : q11EdgeS002G022082P01LogP1 = N3.frac (42542984321357825761) (309445560631868565210849) := rfl
  have hBridge2 : q11EdgeS002G022082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P01LogY = N3.frac (6522498319) (556278312207) := rfl
  have hInt4 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6522498319 : Int) * (6522498319 : Int) * (309445560631868565210849 : Int) = (42542984321357825761 : Int) * 556278312207 * 556278312207 := rfl
  have hBridge8 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) = N3.frac (42542984321357825761) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P01LogY ^ 2) = (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) := pow_two q11EdgeS002G022082P01LogY
  have hBridge10 : (q11EdgeS002G022082P01LogY ^ 2) = N3.frac (42542984321357825761) (309445560631868565210849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (42542984321357825761 : Int) * (309445560631868565210849 : Int) = (42542984321357825761 : Int) * 1 * 309445560631868565210849 := rfl
  have hBridge15 : (q11EdgeS002G022082P01LogP0 * (q11EdgeS002G022082P01LogY ^ 2)) = N3.frac (42542984321357825761) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42542984321357825761 : Int) * 309445560631868565210849 = (42542984321357825761 : Int) * 309445560631868565210849 := rfl
  have hBridge19 : (q11EdgeS002G022082P01LogP0 * (q11EdgeS002G022082P01LogY ^ 2)) = q11EdgeS002G022082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P01LogY ^ 2) 0 q11EdgeS002G022082P01LogP0 q11EdgeS002G022082P01LogP1 q11EdgeS002G022082P01LogP0_exact hBridge19
theorem q11EdgeS002G022082P01LogP2_exact : (q11EdgeS002G022082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P01LogP2 := by
  have hBridge1 : q11EdgeS002G022082P01LogP2 = N3.frac (1809905514967297782520873825837235229121) (95756554994771444415393257462496935167827300801) := rfl
  have hBridge2 : q11EdgeS002G022082P01LogP1 = N3.frac (42542984321357825761) (309445560631868565210849) := rfl
  have hBridge3 : q11EdgeS002G022082P01LogY = N3.frac (6522498319) (556278312207) := rfl
  have hInt4 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6522498319 : Int) * (6522498319 : Int) * (309445560631868565210849 : Int) = (42542984321357825761 : Int) * 556278312207 * 556278312207 := rfl
  have hBridge8 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) = N3.frac (42542984321357825761) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P01LogY ^ 2) = (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) := pow_two q11EdgeS002G022082P01LogY
  have hBridge10 : (q11EdgeS002G022082P01LogY ^ 2) = N3.frac (42542984321357825761) (309445560631868565210849) := hBridge9.trans hBridge8
  have hInt11 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95756554994771444415393257462496935167827300801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42542984321357825761 : Int) * (42542984321357825761 : Int) * (95756554994771444415393257462496935167827300801 : Int) = (1809905514967297782520873825837235229121 : Int) * 309445560631868565210849 * 309445560631868565210849 := rfl
  have hBridge15 : (q11EdgeS002G022082P01LogP1 * (q11EdgeS002G022082P01LogY ^ 2)) = N3.frac (1809905514967297782520873825837235229121) (95756554994771444415393257462496935167827300801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95756554994771444415393257462496935167827300801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95756554994771444415393257462496935167827300801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1809905514967297782520873825837235229121 : Int) * 95756554994771444415393257462496935167827300801 = (1809905514967297782520873825837235229121 : Int) * 95756554994771444415393257462496935167827300801 := rfl
  have hBridge19 : (q11EdgeS002G022082P01LogP1 * (q11EdgeS002G022082P01LogY ^ 2)) = q11EdgeS002G022082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P01LogY ^ 2) 1 q11EdgeS002G022082P01LogP1 q11EdgeS002G022082P01LogP2 q11EdgeS002G022082P01LogP1_exact hBridge19
theorem q11EdgeS002G022082P01LogP3_exact : (q11EdgeS002G022082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P01LogP3 := by
  have hBridge1 : q11EdgeS002G022082P01LogP3 = N3.frac (76998781946392811207754873246956927225598735769837231186081) (29631440844533403703210228125530908888336745763756980568152439111590049) := rfl
  have hBridge2 : q11EdgeS002G022082P01LogP2 = N3.frac (1809905514967297782520873825837235229121) (95756554994771444415393257462496935167827300801) := rfl
  have hBridge3 : q11EdgeS002G022082P01LogY = N3.frac (6522498319) (556278312207) := rfl
  have hInt4 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6522498319 : Int) * (6522498319 : Int) * (309445560631868565210849 : Int) = (42542984321357825761 : Int) * 556278312207 * 556278312207 := rfl
  have hBridge8 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) = N3.frac (42542984321357825761) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P01LogY ^ 2) = (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) := pow_two q11EdgeS002G022082P01LogY
  have hBridge10 : (q11EdgeS002G022082P01LogY ^ 2) = N3.frac (42542984321357825761) (309445560631868565210849) := hBridge9.trans hBridge8
  have hInt11 : (95756554994771444415393257462496935167827300801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29631440844533403703210228125530908888336745763756980568152439111590049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1809905514967297782520873825837235229121 : Int) * (42542984321357825761 : Int) * (29631440844533403703210228125530908888336745763756980568152439111590049 : Int) = (76998781946392811207754873246956927225598735769837231186081 : Int) * 95756554994771444415393257462496935167827300801 * 309445560631868565210849 := rfl
  have hBridge15 : (q11EdgeS002G022082P01LogP2 * (q11EdgeS002G022082P01LogY ^ 2)) = N3.frac (76998781946392811207754873246956927225598735769837231186081) (29631440844533403703210228125530908888336745763756980568152439111590049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29631440844533403703210228125530908888336745763756980568152439111590049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29631440844533403703210228125530908888336745763756980568152439111590049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76998781946392811207754873246956927225598735769837231186081 : Int) * 29631440844533403703210228125530908888336745763756980568152439111590049 = (76998781946392811207754873246956927225598735769837231186081 : Int) * 29631440844533403703210228125530908888336745763756980568152439111590049 := rfl
  have hBridge19 : (q11EdgeS002G022082P01LogP2 * (q11EdgeS002G022082P01LogY ^ 2)) = q11EdgeS002G022082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P01LogY ^ 2) 2 q11EdgeS002G022082P01LogP2 q11EdgeS002G022082P01LogP3 q11EdgeS002G022082P01LogP2_exact hBridge19
theorem q11EdgeS002G022082P01LogP4_exact : (q11EdgeS002G022082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P01LogP4 := by
  have hBridge1 : q11EdgeS002G022082P01LogP4 = N3.frac (3275757973109039377464669715031975132542035949112328677378976144531293366432641) (9169317824466688059211432403174818774680370413902557946532916514125647201737092764149335241601) := rfl
  have hBridge2 : q11EdgeS002G022082P01LogP3 = N3.frac (76998781946392811207754873246956927225598735769837231186081) (29631440844533403703210228125530908888336745763756980568152439111590049) := rfl
  have hBridge3 : q11EdgeS002G022082P01LogY = N3.frac (6522498319) (556278312207) := rfl
  have hInt4 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6522498319 : Int) * (6522498319 : Int) * (309445560631868565210849 : Int) = (42542984321357825761 : Int) * 556278312207 * 556278312207 := rfl
  have hBridge8 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) = N3.frac (42542984321357825761) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P01LogY ^ 2) = (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) := pow_two q11EdgeS002G022082P01LogY
  have hBridge10 : (q11EdgeS002G022082P01LogY ^ 2) = N3.frac (42542984321357825761) (309445560631868565210849) := hBridge9.trans hBridge8
  have hInt11 : (29631440844533403703210228125530908888336745763756980568152439111590049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9169317824466688059211432403174818774680370413902557946532916514125647201737092764149335241601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76998781946392811207754873246956927225598735769837231186081 : Int) * (42542984321357825761 : Int) * (9169317824466688059211432403174818774680370413902557946532916514125647201737092764149335241601 : Int) = (3275757973109039377464669715031975132542035949112328677378976144531293366432641 : Int) * 29631440844533403703210228125530908888336745763756980568152439111590049 * 309445560631868565210849 := rfl
  have hBridge15 : (q11EdgeS002G022082P01LogP3 * (q11EdgeS002G022082P01LogY ^ 2)) = N3.frac (3275757973109039377464669715031975132542035949112328677378976144531293366432641) (9169317824466688059211432403174818774680370413902557946532916514125647201737092764149335241601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9169317824466688059211432403174818774680370413902557946532916514125647201737092764149335241601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9169317824466688059211432403174818774680370413902557946532916514125647201737092764149335241601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3275757973109039377464669715031975132542035949112328677378976144531293366432641 : Int) * 9169317824466688059211432403174818774680370413902557946532916514125647201737092764149335241601 = (3275757973109039377464669715031975132542035949112328677378976144531293366432641 : Int) * 9169317824466688059211432403174818774680370413902557946532916514125647201737092764149335241601 := rfl
  have hBridge19 : (q11EdgeS002G022082P01LogP3 * (q11EdgeS002G022082P01LogY ^ 2)) = q11EdgeS002G022082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P01LogY ^ 2) 3 q11EdgeS002G022082P01LogP3 q11EdgeS002G022082P01LogP4 q11EdgeS002G022082P01LogP3_exact hBridge19
theorem q11EdgeS002G022082P01LogP5_exact : (q11EdgeS002G022082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P01LogP5 := by
  have hBridge1 : q11EdgeS002G022082P01LogP5 = N3.frac (139360520090540752448430603969269117768792701897639082667512925775293099206312909802779772621064801) (2837404694803879685536024426650117108414726537806860180120975170052899932217861484318899866458944918602475358921329249) := rfl
  have hBridge2 : q11EdgeS002G022082P01LogP4 = N3.frac (3275757973109039377464669715031975132542035949112328677378976144531293366432641) (9169317824466688059211432403174818774680370413902557946532916514125647201737092764149335241601) := rfl
  have hBridge3 : q11EdgeS002G022082P01LogY = N3.frac (6522498319) (556278312207) := rfl
  have hInt4 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6522498319 : Int) * (6522498319 : Int) * (309445560631868565210849 : Int) = (42542984321357825761 : Int) * 556278312207 * 556278312207 := rfl
  have hBridge8 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) = N3.frac (42542984321357825761) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P01LogY ^ 2) = (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) := pow_two q11EdgeS002G022082P01LogY
  have hBridge10 : (q11EdgeS002G022082P01LogY ^ 2) = N3.frac (42542984321357825761) (309445560631868565210849) := hBridge9.trans hBridge8
  have hInt11 : (9169317824466688059211432403174818774680370413902557946532916514125647201737092764149335241601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2837404694803879685536024426650117108414726537806860180120975170052899932217861484318899866458944918602475358921329249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3275757973109039377464669715031975132542035949112328677378976144531293366432641 : Int) * (42542984321357825761 : Int) * (2837404694803879685536024426650117108414726537806860180120975170052899932217861484318899866458944918602475358921329249 : Int) = (139360520090540752448430603969269117768792701897639082667512925775293099206312909802779772621064801 : Int) * 9169317824466688059211432403174818774680370413902557946532916514125647201737092764149335241601 * 309445560631868565210849 := rfl
  have hBridge15 : (q11EdgeS002G022082P01LogP4 * (q11EdgeS002G022082P01LogY ^ 2)) = N3.frac (139360520090540752448430603969269117768792701897639082667512925775293099206312909802779772621064801) (2837404694803879685536024426650117108414726537806860180120975170052899932217861484318899866458944918602475358921329249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2837404694803879685536024426650117108414726537806860180120975170052899932217861484318899866458944918602475358921329249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2837404694803879685536024426650117108414726537806860180120975170052899932217861484318899866458944918602475358921329249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139360520090540752448430603969269117768792701897639082667512925775293099206312909802779772621064801 : Int) * 2837404694803879685536024426650117108414726537806860180120975170052899932217861484318899866458944918602475358921329249 = (139360520090540752448430603969269117768792701897639082667512925775293099206312909802779772621064801 : Int) * 2837404694803879685536024426650117108414726537806860180120975170052899932217861484318899866458944918602475358921329249 := rfl
  have hBridge19 : (q11EdgeS002G022082P01LogP4 * (q11EdgeS002G022082P01LogY ^ 2)) = q11EdgeS002G022082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P01LogY ^ 2) 4 q11EdgeS002G022082P01LogP4 q11EdgeS002G022082P01LogP5 q11EdgeS002G022082P01LogP4_exact hBridge19
theorem q11EdgeS002G022082P01LogP6_exact : (q11EdgeS002G022082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P01LogP6 := by
  have hBridge1 : q11EdgeS002G022082P01LogP6 = N3.frac (5928812421228147515979879079367548737188243762609903311448594106181975811356548434181094481788208935321524598048138561) (878022286523082472891573334705426650766918234449218244782811694181835618369402536907074489033870564451358279902001713033078027411361035822401) := rfl
  have hBridge2 : q11EdgeS002G022082P01LogP5 = N3.frac (139360520090540752448430603969269117768792701897639082667512925775293099206312909802779772621064801) (2837404694803879685536024426650117108414726537806860180120975170052899932217861484318899866458944918602475358921329249) := rfl
  have hBridge3 : q11EdgeS002G022082P01LogY = N3.frac (6522498319) (556278312207) := rfl
  have hInt4 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6522498319 : Int) * (6522498319 : Int) * (309445560631868565210849 : Int) = (42542984321357825761 : Int) * 556278312207 * 556278312207 := rfl
  have hBridge8 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) = N3.frac (42542984321357825761) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P01LogY ^ 2) = (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) := pow_two q11EdgeS002G022082P01LogY
  have hBridge10 : (q11EdgeS002G022082P01LogY ^ 2) = N3.frac (42542984321357825761) (309445560631868565210849) := hBridge9.trans hBridge8
  have hInt11 : (2837404694803879685536024426650117108414726537806860180120975170052899932217861484318899866458944918602475358921329249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (878022286523082472891573334705426650766918234449218244782811694181835618369402536907074489033870564451358279902001713033078027411361035822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139360520090540752448430603969269117768792701897639082667512925775293099206312909802779772621064801 : Int) * (42542984321357825761 : Int) * (878022286523082472891573334705426650766918234449218244782811694181835618369402536907074489033870564451358279902001713033078027411361035822401 : Int) = (5928812421228147515979879079367548737188243762609903311448594106181975811356548434181094481788208935321524598048138561 : Int) * 2837404694803879685536024426650117108414726537806860180120975170052899932217861484318899866458944918602475358921329249 * 309445560631868565210849 := rfl
  have hBridge15 : (q11EdgeS002G022082P01LogP5 * (q11EdgeS002G022082P01LogY ^ 2)) = N3.frac (5928812421228147515979879079367548737188243762609903311448594106181975811356548434181094481788208935321524598048138561) (878022286523082472891573334705426650766918234449218244782811694181835618369402536907074489033870564451358279902001713033078027411361035822401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (878022286523082472891573334705426650766918234449218244782811694181835618369402536907074489033870564451358279902001713033078027411361035822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (878022286523082472891573334705426650766918234449218244782811694181835618369402536907074489033870564451358279902001713033078027411361035822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5928812421228147515979879079367548737188243762609903311448594106181975811356548434181094481788208935321524598048138561 : Int) * 878022286523082472891573334705426650766918234449218244782811694181835618369402536907074489033870564451358279902001713033078027411361035822401 = (5928812421228147515979879079367548737188243762609903311448594106181975811356548434181094481788208935321524598048138561 : Int) * 878022286523082472891573334705426650766918234449218244782811694181835618369402536907074489033870564451358279902001713033078027411361035822401 := rfl
  have hBridge19 : (q11EdgeS002G022082P01LogP5 * (q11EdgeS002G022082P01LogY ^ 2)) = q11EdgeS002G022082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P01LogY ^ 2) 5 q11EdgeS002G022082P01LogP5 q11EdgeS002G022082P01LogP6 q11EdgeS002G022082P01LogP5_exact hBridge19
def q11EdgeS002G022082P01LogPositive : QI := ⟨((1550032033047 : Rat) / 1099511627776), ((1550032033049 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082P01LogPositive_exact : logPos q11EdgeS002G022082P01LogArgument q11EdgeS002G022082P01LogK = q11EdgeS002G022082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082P01LogArgument q11EdgeS002G022082P01LogK q11EdgeS002G022082P01LogDown q11EdgeS002G022082P01LogUp q11EdgeS002G022082P01LogY q11EdgeS002G022082P01LogH0 q11EdgeS002G022082P01LogP6 q11EdgeS002G022082P01LogPositive
    q11EdgeS002G022082P01LogDown_exact q11EdgeS002G022082P01LogUp_exact q11EdgeS002G022082P01LogY_exact q11EdgeS002G022082P01LogH0_exact q11EdgeS002G022082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P01LogDown = N3.frac (281400405263) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G022082P01LogUp = N3.frac (1125601621053) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G022082P01LogY = N3.frac (6522498319) (556278312207) := rfl
  have hBridge7 : q11EdgeS002G022082P01LogH0 = N3.frac (121383430355328281661756889283162448381148948192179874168723684472652938959347533006866828372111424923763796096858590252) (121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985) := rfl
  have hBridge8 : q11EdgeS002G022082P01LogP6 = N3.frac (5928812421228147515979879079367548737188243762609903311448594106181975811356548434181094481788208935321524598048138561) (878022286523082472891573334705426650766918234449218244782811694181835618369402536907074489033870564451358279902001713033078027411361035822401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (281400405263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281400405262 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (556278312207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556278312206 rfl
  have hInt15 : (0 : Int) * 556278312207 ≤ (6522498319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6522498319 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G022082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67519875272153583524778591954350669572813126288482367910259650117805896033556269461732702738439503784065904009525497363307243819895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6522498319 : Int) * (121383430355328281661756889283162448381148948192179874168723684472652938959347533006866828372111424923763796096858590252 : Int) * (67519875272153583524778591954350669572813126288482367910259650117805896033556269461732702738439503784065904009525497363307243819895 : Int) = (791723220447082289831967836936096184569968285872111318211131754348365195832753893374085903513958275545944063194818916099379786388 : Int) * 556278312207 * 121377867499943742103485489362255009637741079672849018816286160052262941544875185718086272065188199295772557020523528985 := rfl
  have hBridge21 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogH0) = N3.frac (791723220447082289831967836936096184569968285872111318211131754348365195832753893374085903513958275545944063194818916099379786388) (67519875272153583524778591954350669572813126288482367910259650117805896033556269461732702738439503784065904009525497363307243819895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (67519875272153583524778591954350669572813126288482367910259650117805896033556269461732702738439503784065904009525497363307243819895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67519875272153583524778591954350669572813126288482367910259650117805896033556269461732702738439503784065904009525497363307243819895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (791723220447082289831967836936096184569968285872111318211131754348365195832753893374085903513958275545944063194818916099379786388 : Int) * (67519875272153583524778591954350669572813126288482367910259650117805896033556269461732702738439503784065904009525497363307243819895 : Int) = (1583446440894164579663935673872192369139936571744222636422263508696730391665507786748171807027916551091888126389637832198759572776 : Int) * 1 * 67519875272153583524778591954350669572813126288482367910259650117805896033556269461732702738439503784065904009525497363307243819895 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogH0)) = N3.frac (1583446440894164579663935673872192369139936571744222636422263508696730391665507786748171807027916551091888126389637832198759572776) (67519875272153583524778591954350669572813126288482367910259650117805896033556269461732702738439503784065904009525497363307243819895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (878022286523082472891573334705426650766918234449218244782811694181835618369402536907074489033870564451358279902001713033078027411361035822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (488424755627191280367188245542701434812458097610183449458373472523373759543647408681651422757788447649499996892540202286863399850528798304008494482349007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6522498319 : Int) * (5928812421228147515979879079367548737188243762609903311448594106181975811356548434181094481788208935321524598048138561 : Int) * (488424755627191280367188245542701434812458097610183449458373472523373759543647408681651422757788447649499996892540202286863399850528798304008494482349007 : Int) = (38670669051126912088462786932998104221460892728185329401675988512485244737671748271588270899043768894655423915286134445201578959 : Int) * 556278312207 * 878022286523082472891573334705426650766918234449218244782811694181835618369402536907074489033870564451358279902001713033078027411361035822401 := rfl
  have hBridge31 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogP6) = N3.frac (38670669051126912088462786932998104221460892728185329401675988512485244737671748271588270899043768894655423915286134445201578959) (488424755627191280367188245542701434812458097610183449458373472523373759543647408681651422757788447649499996892540202286863399850528798304008494482349007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (556278312207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (6522498319 : Int) * (6522498319 : Int) * (309445560631868565210849 : Int) = (42542984321357825761 : Int) * 556278312207 * 556278312207 := rfl
  have hBridge36 : (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) = N3.frac (42542984321357825761) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G022082P01LogY ^ 2) = (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogY) := pow_two q11EdgeS002G022082P01LogY
  have hBridge38 : (q11EdgeS002G022082P01LogY ^ 2) = N3.frac (42542984321357825761) (309445560631868565210849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 309445560631868565210849 - (42542984321357825761 : Int) * 1) * (309445560631868565210849 : Int) = (309403017647547207385088 : Int) * 1 * 309445560631868565210849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G022082P01LogY ^ 2)) = N3.frac (309403017647547207385088) (309445560631868565210849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (488424755627191280367188245542701434812458097610183449458373472523373759543647408681651422757788447649499996892540202286863399850528798304008494482349007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (309445560631868565210849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (488357606346786736489881870148114951035293028697335678426361927442206227091460417920966170402666999181333616260307170156274362409121250214741568110198784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (309403017647547207385088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (38670669051126912088462786932998104221460892728185329401675988512485244737671748271588270899043768894655423915286134445201578959 : Int) * 309445560631868565210849 * (488357606346786736489881870148114951035293028697335678426361927442206227091460417920966170402666999181333616260307170156274362409121250214741568110198784 : Int) = (38670669051126912088462786932998104221460892728185329401675988512485244737671748271588270899043768894655423915286134445201578959 : Int) * 488424755627191280367188245542701434812458097610183449458373472523373759543647408681651422757788447649499996892540202286863399850528798304008494482349007 * (309403017647547207385088 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogP6) / ((1 : Rat) - (q11EdgeS002G022082P01LogY ^ 2))) = N3.frac (38670669051126912088462786932998104221460892728185329401675988512485244737671748271588270899043768894655423915286134445201578959) (488357606346786736489881870148114951035293028697335678426361927442206227091460417920966170402666999181333616260307170156274362409121250214741568110198784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (488357606346786736489881870148114951035293028697335678426361927442206227091460417920966170402666999181333616260307170156274362409121250214741568110198784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (244178803173393368244940935074057475517646514348667839213180963721103113545730208960483085201333499590666808130153585078137181204560625107370784055099392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (38670669051126912088462786932998104221460892728185329401675988512485244737671748271588270899043768894655423915286134445201578959 : Int) * (244178803173393368244940935074057475517646514348667839213180963721103113545730208960483085201333499590666808130153585078137181204560625107370784055099392 : Int) = (38670669051126912088462786932998104221460892728185329401675988512485244737671748271588270899043768894655423915286134445201578959 : Int) * 1 * 488357606346786736489881870148114951035293028697335678426361927442206227091460417920966170402666999181333616260307170156274362409121250214741568110198784 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogP6) / ((1 : Rat) - (q11EdgeS002G022082P01LogY ^ 2)))) = N3.frac (38670669051126912088462786932998104221460892728185329401675988512485244737671748271588270899043768894655423915286134445201578959) (244178803173393368244940935074057475517646514348667839213180963721103113545730208960483085201333499590666808130153585078137181204560625107370784055099392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G022082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G022082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G022082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G022082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1125601621053 : Int) * 274877906944 - (281400405263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G022082P01LogUp - q11EdgeS002G022082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1125601621052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (281400405263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1125601621052 : Int) = (1 : Int) * 1099511627776 * (281400405263 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G022082P01LogUp - q11EdgeS002G022082P01LogDown) / q11EdgeS002G022082P01LogDown) = N3.frac (1) (1125601621052) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (67519875272153583524778591954350669572813126288482367910259650117805896033556269461732702738439503784065904009525497363307243819895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (244178803173393368244940935074057475517646514348667839213180963721103113545730208960483085201333499590666808130153585078137181204560625107370784055099392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1583446440894164579663935673872192369139936571744222636422263508696730391665507786748171807027916551091888126389637832198759572776 : Int) * 244178803173393368244940935074057475517646514348667839213180963721103113545730208960483085201333499590666808130153585078137181204560625107370784055099392 - (38670669051126912088462786932998104221460892728185329401675988512485244737671748271588270899043768894655423915286134445201578959 : Int) * 67519875272153583524778591954350669572813126288482367910259650117805896033556269461732702738439503784065904009525497363307243819895) * (94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920 : Int) = (2204653981931653587693427414305776750049599428740560061927904322710919058425469926364468800410760303582783609217405335258594297883541485038394430861340081 : Int) * 67519875272153583524778591954350669572813126288482367910259650117805896033556269461732702738439503784065904009525497363307243819895 * 244178803173393368244940935074057475517646514348667839213180963721103113545730208960483085201333499590666808130153585078137181204560625107370784055099392 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogP6) / ((1 : Rat) - (q11EdgeS002G022082P01LogY ^ 2))))) = N3.frac (2204653981931653587693427414305776750049599428740560061927904322710919058425469926364468800410760303582783609217405335258594297883541485038394430861340081) (94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G022082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8965381548095364262991167068816387946538344194816314515788523772489995833883870167711828975917186483612701523791230226047784305930694643625045000192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2204653981931653587693427414305776750049599428740560061927904322710919058425469926364468800410760303582783609217405335258594297883541485038394430861340081 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920) * (8965381548095364262991167068816387946538344194816314515788523772489995833883870167711828975917186483612701523791230226047784305930694643625045000192000000000000000000000 : Int) = (12638910073326017587324875023549133412832152292980622250310481808717690344973506261602407073160346747095004488787089606256870217239494468454569016365783808458964429206753 : Int) * 94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogP6) / ((1 : Rat) - (q11EdgeS002G022082P01LogY ^ 2))))) + ((q11EdgeS002G022082P01LogK : Rat) * L2.lo)) = N3.frac (12638910073326017587324875023549133412832152292980622250310481808717690344973506261602407073160346747095004488787089606256870217239494468454569016365783808458964429206753) (8965381548095364262991167068816387946538344194816314515788523772489995833883870167711828975917186483612701523791230226047784305930694643625045000192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (67519875272153583524778591954350669572813126288482367910259650117805896033556269461732702738439503784065904009525497363307243819895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (244178803173393368244940935074057475517646514348667839213180963721103113545730208960483085201333499590666808130153585078137181204560625107370784055099392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1583446440894164579663935673872192369139936571744222636422263508696730391665507786748171807027916551091888126389637832198759572776 : Int) * 244178803173393368244940935074057475517646514348667839213180963721103113545730208960483085201333499590666808130153585078137181204560625107370784055099392 + (38670669051126912088462786932998104221460892728185329401675988512485244737671748271588270899043768894655423915286134445201578959 : Int) * 67519875272153583524778591954350669572813126288482367910259650117805896033556269461732702738439503784065904009525497363307243819895) * (94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920 : Int) = (2204653981931653587693457190720946117771907545086498470468154847598319761129109216875623414049208310828952732185997598960643182559956255361917236077138511 : Int) * 67519875272153583524778591954350669572813126288482367910259650117805896033556269461732702738439503784065904009525497363307243819895 * 244178803173393368244940935074057475517646514348667839213180963721103113545730208960483085201333499590666808130153585078137181204560625107370784055099392 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogP6) / ((1 : Rat) - (q11EdgeS002G022082P01LogY ^ 2))))) = N3.frac (2204653981931653587693457190720946117771907545086498470468154847598319761129109216875623414049208310828952732185997598960643182559956255361917236077138511) (94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1125601621052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2204653981931653587693457190720946117771907545086498470468154847598319761129109216875623414049208310828952732185997598960643182559956255361917236077138511 : Int) * 1125601621052 + (1 : Int) * 94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920) * (94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920 : Int) = (2204653982015172336657140028050647113700348622097007654889177141512714818444930331648772299272413089574475477704182614405964320252175442032545212153467471 : Int) * 94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920 * 1125601621052 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogP6) / ((1 : Rat) - (q11EdgeS002G022082P01LogY ^ 2))))) + ((q11EdgeS002G022082P01LogUp - q11EdgeS002G022082P01LogDown) / q11EdgeS002G022082P01LogDown)) = N3.frac (2204653982015172336657140028050647113700348622097007654889177141512714818444930331648772299272413089574475477704182614405964320252175442032545212153467471) (94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G022082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8965381548095364262991167068816387946538344194816314515788523772489995833883870167711828975917186483612701523791230226047784305930694643625045000192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2204653982015172336657140028050647113700348622097007654889177141512714818444930331648772299272413089574475477704182614405964320252175442032545212153467471 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920) * (8965381548095364262991167068816387946538344194816314515788523772489995833883870167711828975917186483612701523791230226047784305930694643625045000192000000000000000000000 : Int) = (12638910073333982555925313169395346110547849935627742902424383007567394133369732166768036736274118667002694903606025389054891864180570004944467355715496091720518718425887 : Int) * 94008839221756446774302260003512128074293908024237118097074671032624698715106130449785987802513397342406721130109130255082814763755840666337751861213265920 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogP6) / ((1 : Rat) - (q11EdgeS002G022082P01LogY ^ 2))))) + ((q11EdgeS002G022082P01LogUp - q11EdgeS002G022082P01LogDown) / q11EdgeS002G022082P01LogDown)) + ((q11EdgeS002G022082P01LogK : Rat) * L2.hi)) = N3.frac (12638910073333982555925313169395346110547849935627742902424383007567394133369732166768036736274118667002694903606025389054891864180570004944467355715496091720518718425887) (8965381548095364262991167068816387946538344194816314515788523772489995833883870167711828975917186483612701523791230226047784305930694643625045000192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8965381548095364262991167068816387946538344194816314515788523772489995833883870167711828975917186483612701523791230226047784305930694643625045000192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1550032033047 : Int) * 8965381548095364262991167068816387946538344194816314515788523772489995833883870167711828975917186483612701523791230226047784305930694643625045000192000000000000000000000 ≤ (12638910073326017587324875023549133412832152292980622250310481808717690344973506261602407073160346747095004488787089606256870217239494468454569016365783808458964429206753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 855436570950089397572446733374775692472601632779091514466046585363483129631963558628205852590292510204206398977803448676862306749422674409873723796577656399707481571328 rfl
  have hInt114 : (12638910073326017587324875023549133412832152292980622250310481808717690344973506261602407073160346747095004488787089606256870217239494468454569016365783808458964429206753 : Int) * 1099511627776 < ((1550032033047 : Int)+1) * 8965381548095364262991167068816387946538344194816314515788523772489995833883870167711828975917186483612701523791230226047784305930694643625045000192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8109944977145274865418720335441612254065742562037223001322477187126512704251906609083623123326893973408495124813426777370921999181271969215171276395422343600292518428671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogP6) / ((1 : Rat) - (q11EdgeS002G022082P01LogY ^ 2))))) + ((q11EdgeS002G022082P01LogK : Rat) * L2.lo))) = N3.frac (1550032033047) 1099511627776 := root129_rdn_cert (1550032033047 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8965381548095364262991167068816387946538344194816314515788523772489995833883870167711828975917186483612701523791230226047784305930694643625045000192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1550032033049 : Int)-1) * 8965381548095364262991167068816387946538344194816314515788523772489995833883870167711828975917186483612701523791230226047784305930694643625045000192000000000000000000000 < (12638910073333982555925313169395346110547849935627742902424383007567394133369732166768036736274118667002694903606025389054891864180570004944467355715496091720518718425887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 647630613907199420753895894665339680315843203184899503553193967841692739428571169130245217578493684832259727452134083295412282999336509946214609777732555524419786637311 rfl
  have hInt118 : (12638910073333982555925313169395346110547849935627742902424383007567394133369732166768036736274118667002694903606025389054891864180570004944467355715496091720518718425887 : Int) * 1099511627776 ≤ (1550032033049 : Int) * 8965381548095364262991167068816387946538344194816314515788523772489995833883870167711828975917186483612701523791230226047784305930694643625045000192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8317750934188164842237271174151048266222500991631415012235329804648303094455298998581583758338692798780441796339096142752372022931358133678830390414267444475580213362688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogP6) / ((1 : Rat) - (q11EdgeS002G022082P01LogY ^ 2))))) + ((q11EdgeS002G022082P01LogUp - q11EdgeS002G022082P01LogDown) / q11EdgeS002G022082P01LogDown)) + ((q11EdgeS002G022082P01LogK : Rat) * L2.hi))) = N3.frac (1550032033049) 1099511627776 := root129_rup_cert (1550032033049 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G022082P01LogPositive.lo = N3.frac (1550032033047) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G022082P01LogPositive.hi = N3.frac (1550032033049) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1550032033047 : Int) * 1099511627776 = (1550032033047 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogP6) / ((1 : Rat) - (q11EdgeS002G022082P01LogY ^ 2))))) + ((q11EdgeS002G022082P01LogK : Rat) * L2.lo))) = q11EdgeS002G022082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1550032033049 : Int) * 1099511627776 = (1550032033049 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P01LogY * q11EdgeS002G022082P01LogP6) / ((1 : Rat) - (q11EdgeS002G022082P01LogY ^ 2))))) + ((q11EdgeS002G022082P01LogUp - q11EdgeS002G022082P01LogDown) / q11EdgeS002G022082P01LogDown)) + ((q11EdgeS002G022082P01LogK : Rat) * L2.hi))) = q11EdgeS002G022082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G022082P01LogValue : QI := ⟨((1550032033047 : Rat) / 1099511627776), ((1550032033049 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082P01LogValue_exact : logI q11EdgeS002G022082P01LogArgument = q11EdgeS002G022082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082P01LogArgument q11EdgeS002G022082P01LogK q11EdgeS002G022082P01LogPositive q11EdgeS002G022082P01LogValue q11EdgeS002G022082P01LogK_exact q11EdgeS002G022082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P01LogArgument = N3.frac (25911872266799364752515896593607873688016449) (6327817125065737354199055325269312006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6327817125065737354199055325269312006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6327817125065737354199055325269312006249999 rfl
  have hInt7 : (0 : Int) * 6327817125065737354199055325269312006250000 < (25911872266799364752515896593607873688016449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25911872266799364752515896593607873688016448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P01LogPositive.lo = N3.frac (1550032033047) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G022082P01LogPositive.hi = N3.frac (1550032033049) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G022082P01LogValue.lo = N3.frac (1550032033047) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G022082P01LogValue.hi = N3.frac (1550032033049) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1550032033047 : Int) * 1099511627776 = (1550032033047 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G022082P01LogPositive.lo = q11EdgeS002G022082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1550032033049 : Int) * 1099511627776 = (1550032033049 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G022082P01LogPositive.hi = q11EdgeS002G022082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082P01AtanMagnitude : Rat := ((5070351374823713232607 : Rat) / 451009093725000000000)
def q11EdgeS002G022082P01AtanReduced : Rat := ((451009093725000000000 : Rat) / 5070351374823713232607)
def q11EdgeS002G022082P01AtanRatio : Rat := ((451009093725000000000 : Rat) / 5070351374823713232607)
def q11EdgeS002G022082P01AtanDown : Rat := ((12225231205 : Rat) / 137438953472)
def q11EdgeS002G022082P01AtanUp : Rat := ((97801849641 : Rat) / 1099511627776)
def q11EdgeS002G022082P01AtanIndex : Nat := 0
theorem q11EdgeS002G022082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082P01AtanArgument = q11EdgeS002G022082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082P01AtanArgument = N3.frac (5070351374823713232607) (451009093725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (451009093725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451009093724999999999 rfl
  have hInt5 : (0 : Int) * 451009093725000000000 ≤ (5070351374823713232607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5070351374823713232607 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082P01AtanMagnitude = N3.frac (5070351374823713232607) (451009093725000000000) := rfl
  have hInt8 : (451009093725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (451009093725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5070351374823713232607 : Int) * 451009093725000000000 = (5070351374823713232607 : Int) * 451009093725000000000 := rfl
  have hBridge11 : q11EdgeS002G022082P01AtanArgument = q11EdgeS002G022082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082P01AtanMagnitude = q11EdgeS002G022082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G022082P01AtanMagnitude = N3.frac (5070351374823713232607) (451009093725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (451009093725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451009093724999999999 rfl
  have hInt5 : (1 : Int) * 451009093725000000000 < (5070351374823713232607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619342281098713232606 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (451009093725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5070351374823713232607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5070351374823713232607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 451009093725000000000 * (5070351374823713232607 : Int) = (451009093725000000000 : Int) * 1 * (5070351374823713232607 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082P01AtanMagnitude) = N3.frac (451009093725000000000) (5070351374823713232607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082P01AtanReduced = N3.frac (451009093725000000000) (5070351374823713232607) := rfl
  have hInt14 : (5070351374823713232607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5070351374823713232607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (451009093725000000000 : Int) * 5070351374823713232607 = (451009093725000000000 : Int) * 5070351374823713232607 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082P01AtanMagnitude) = q11EdgeS002G022082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082P01AtanIndex_exact : atIdx q11EdgeS002G022082P01AtanReduced = q11EdgeS002G022082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G022082P01AtanReduced = N3.frac (451009093725000000000) (5070351374823713232607) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5070351374823713232607 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5070351374823713232606 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (451009093725000000000 : Int) * 8 < (1 : Int) * 5070351374823713232607 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1462278625023713232606 rfl
  have hBridge13 : q11EdgeS002G022082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G022082P01AtanIndex]
theorem q11EdgeS002G022082P01AtanRatio_exact : (q11EdgeS002G022082P01AtanReduced - (q11EdgeS002G022082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082P01AtanReduced * ((q11EdgeS002G022082P01AtanIndex : Rat) / 4)) = q11EdgeS002G022082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G022082P01AtanReduced = N3.frac (451009093725000000000) (5070351374823713232607) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G022082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G022082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G022082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5070351374823713232607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5070351374823713232607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((451009093725000000000 : Int) * 1 - (0 : Int) * 5070351374823713232607) * (5070351374823713232607 : Int) = (451009093725000000000 : Int) * 5070351374823713232607 * 1 := rfl
  have hBridge16 : (q11EdgeS002G022082P01AtanReduced - ((q11EdgeS002G022082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (451009093725000000000) (5070351374823713232607) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5070351374823713232607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (451009093725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5070351374823713232607 * 1 := rfl
  have hBridge22 : (q11EdgeS002G022082P01AtanReduced * ((q11EdgeS002G022082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082P01AtanReduced * ((q11EdgeS002G022082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5070351374823713232607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5070351374823713232607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (451009093725000000000 : Int) * 1 * (5070351374823713232607 : Int) = (451009093725000000000 : Int) * 5070351374823713232607 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082P01AtanReduced - ((q11EdgeS002G022082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P01AtanReduced * ((q11EdgeS002G022082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (451009093725000000000) (5070351374823713232607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082P01AtanRatio = N3.frac (451009093725000000000) (5070351374823713232607) := rfl
  have hInt35 : (5070351374823713232607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5070351374823713232607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (451009093725000000000 : Int) * 5070351374823713232607 = (451009093725000000000 : Int) * 5070351374823713232607 := rfl
  have hBridge38 : ((q11EdgeS002G022082P01AtanReduced - ((q11EdgeS002G022082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P01AtanReduced * ((q11EdgeS002G022082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082P01AtanDown_exact : rdn q11EdgeS002G022082P01AtanRatio = q11EdgeS002G022082P01AtanDown := by
  have hBridge1 : q11EdgeS002G022082P01AtanRatio = N3.frac (451009093725000000000) (5070351374823713232607) := rfl
  have hInt2 : 0 < (5070351374823713232607 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97801849640 : Int) * 5070351374823713232607 ≤ (451009093725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 877214223691840788520 rfl
  have hInt4 : (451009093725000000000 : Int) * 1099511627776 < ((97801849640 : Int)+1) * 5070351374823713232607 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4193137151131872444086 rfl
  have hBridge5 : (rdn q11EdgeS002G022082P01AtanRatio) = N3.frac (97801849640) 1099511627776 := root129_rdn_cert (97801849640 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P01AtanDown = N3.frac (12225231205) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97801849640 : Int) * 137438953472 = (12225231205 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082P01AtanRatio) = q11EdgeS002G022082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082P01AtanUp_exact : rup q11EdgeS002G022082P01AtanRatio = q11EdgeS002G022082P01AtanUp := by
  have hBridge1 : q11EdgeS002G022082P01AtanRatio = N3.frac (451009093725000000000) (5070351374823713232607) := rfl
  have hInt2 : 0 < (5070351374823713232607 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97801849641 : Int)-1) * 5070351374823713232607 < (451009093725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 877214223691840788519 rfl
  have hInt4 : (451009093725000000000 : Int) * 1099511627776 ≤ (97801849641 : Int) * 5070351374823713232607 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4193137151131872444087 rfl
  have hBridge5 : (rup q11EdgeS002G022082P01AtanRatio) = N3.frac (97801849641) 1099511627776 := root129_rup_cert (97801849641 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P01AtanUp = N3.frac (97801849641) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97801849641 : Int) * 1099511627776 = (97801849641 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082P01AtanRatio) = q11EdgeS002G022082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082P01AtanH0 : Rat := ((151111477646103544935628612787026372868509074156707523989560968125480441458143189295016396034589208137892464914187 : Rat) / (63 * 2 ^ 370))
def q11EdgeS002G022082P01AtanH1 : Rat := ((2660988612068818110772554456124718428270071521242152279920574941118942044908863111966890621 : Rat) / (63 * 2 ^ 296))
def q11EdgeS002G022082P01AtanH2 : Rat := ((422234082025934591286287159200765648964942140129862367009063170031527 : Rat) / (315 * 2 ^ 222))
def q11EdgeS002G022082P01AtanH3 : Rat := ((3191673194801957186443962062294574666576874829 : Rat) / (63 * 2 ^ 148))
def q11EdgeS002G022082P01AtanH4 : Rat := ((18767183522193003421309 : Rat) / (9 * 2 ^ 74))
def q11EdgeS002G022082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P01AtanP1 : Rat := ((149456278015705752025 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G022082P01AtanP2 : Rat := ((22337179038307930481941596546670791600625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G022082P01AtanP3 : Rat := ((3338431640435944902627429564983383259837682765939869085015625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G022082P01AtanP4 : Rat := ((498949567389423202056868957026804773573629591066664792526168584253969049500390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G022082P01AtanP5 : Rat := ((74571145259569746524660886070254841477930814683319469201098566678341697973164299872071835296884765625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G022082P01AtanP6 : Rat := ((11145125817863834112646307941350764542607757972884742437254269774006852337102242787939696250474921533374358133906494140625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G022082P01AtanH6_exact : hsum (-q11EdgeS002G022082P01AtanDown ^ 2) 6 0 = q11EdgeS002G022082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G022082P01AtanDown = N3.frac (12225231205) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12225231205 : Int) * (12225231205 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (149456278015705752025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P01AtanDown ^ 2) = (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) := pow_two q11EdgeS002G022082P01AtanDown
  have hBridge8 : (q11EdgeS002G022082P01AtanDown ^ 2) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P01AtanDown ^ 2)) = N3.frac (-149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082P01AtanH5_exact : hsum (-q11EdgeS002G022082P01AtanDown ^ 2) 5 1 = q11EdgeS002G022082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G022082P01AtanDown = N3.frac (12225231205) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12225231205 : Int) * (12225231205 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (149456278015705752025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P01AtanDown ^ 2) = (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) := pow_two q11EdgeS002G022082P01AtanDown
  have hBridge8 : (q11EdgeS002G022082P01AtanDown ^ 2) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P01AtanDown ^ 2)) = N3.frac (-149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-149456278015705752025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH6)) = q11EdgeS002G022082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P01AtanDown ^ 2) 5 0 q11EdgeS002G022082P01AtanH6 q11EdgeS002G022082P01AtanH5 q11EdgeS002G022082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d1373d4b2fd05988 : q11EdgeS002G022082P01AtanH4 = N3.frac (18767183522193003421309) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P01AtanH4_exact : hsum (-q11EdgeS002G022082P01AtanDown ^ 2) 4 2 = q11EdgeS002G022082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G022082P01AtanDown = N3.frac (12225231205) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12225231205 : Int) * (12225231205 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (149456278015705752025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P01AtanDown ^ 2) = (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) := pow_two q11EdgeS002G022082P01AtanDown
  have hBridge8 : (q11EdgeS002G022082P01AtanDown ^ 2) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P01AtanDown ^ 2)) = N3.frac (-149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P01AtanH4 = N3.frac (18767183522193003421309) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d1373d4b2fd05988
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-149456278015705752025 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-13586934365064159275 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH5) = N3.frac (-13586934365064159275) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-13586934365064159275 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18767183522193003421309 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH5)) = N3.frac (18767183522193003421309) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18767183522193003421309 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18767183522193003421309 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH5)) = q11EdgeS002G022082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P01AtanDown ^ 2) 4 1 q11EdgeS002G022082P01AtanH5 q11EdgeS002G022082P01AtanH4 q11EdgeS002G022082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7a0d3b75029b810c : q11EdgeS002G022082P01AtanH3 = N3.frac (3191673194801957186443962062294574666576874829) (((63 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P01AtanH3_exact : hsum (-q11EdgeS002G022082P01AtanDown ^ 2) 3 3 = q11EdgeS002G022082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G022082P01AtanDown = N3.frac (12225231205) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12225231205 : Int) * (12225231205 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (149456278015705752025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P01AtanDown ^ 2) = (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) := pow_two q11EdgeS002G022082P01AtanDown
  have hBridge8 : (q11EdgeS002G022082P01AtanDown ^ 2) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P01AtanDown ^ 2)) = N3.frac (-149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P01AtanH3 = N3.frac (3191673194801957186443962062294574666576874829) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7a0d3b75029b810c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P01AtanH4 = N3.frac (18767183522193003421309) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d1373d4b2fd05988
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-149456278015705752025 : Int) * (18767183522193003421309 : Int) * (((9 * 2 ^ 148 : Nat) : Int) : Int) = (-2804873398064649419597338423827055754900725 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH4) = N3.frac (-2804873398064649419597338423827055754900725) (((9 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 148 : Nat) : Int) + (-2804873398064649419597338423827055754900725 : Int) * 7) * (((63 * 2 ^ 148 : Nat) : Int) : Int) = (3191673194801957186443962062294574666576874829 : Int) * 7 * ((9 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH4)) = N3.frac (3191673194801957186443962062294574666576874829) (((63 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (3191673194801957186443962062294574666576874829 : Int) * ((63 * 2 ^ 148 : Nat) : Int) = (3191673194801957186443962062294574666576874829 : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH4)) = q11EdgeS002G022082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P01AtanDown ^ 2) 3 2 q11EdgeS002G022082P01AtanH4 q11EdgeS002G022082P01AtanH3 q11EdgeS002G022082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7c05a3c7ed7b0fe5 : q11EdgeS002G022082P01AtanH2 = N3.frac (422234082025934591286287159200765648964942140129862367009063170031527) (((315 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P01AtanH2_exact : hsum (-q11EdgeS002G022082P01AtanDown ^ 2) 2 4 = q11EdgeS002G022082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G022082P01AtanDown = N3.frac (12225231205) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12225231205 : Int) * (12225231205 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (149456278015705752025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P01AtanDown ^ 2) = (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) := pow_two q11EdgeS002G022082P01AtanDown
  have hBridge8 : (q11EdgeS002G022082P01AtanDown ^ 2) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P01AtanDown ^ 2)) = N3.frac (-149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P01AtanH2 = N3.frac (422234082025934591286287159200765648964942140129862367009063170031527) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7c05a3c7ed7b0fe5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P01AtanH3 = N3.frac (3191673194801957186443962062294574666576874829) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7a0d3b75029b810c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-149456278015705752025 : Int) * (3191673194801957186443962062294574666576874829 : Int) * (((63 * 2 ^ 222 : Nat) : Int) : Int) = (-477015596337597095943665683958706828968576905030329913663738278725 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH3) = N3.frac (-477015596337597095943665683958706828968576905030329913663738278725) (((63 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 222 : Nat) : Int) + (-477015596337597095943665683958706828968576905030329913663738278725 : Int) * 5) * (((315 * 2 ^ 222 : Nat) : Int) : Int) = (422234082025934591286287159200765648964942140129862367009063170031527 : Int) * 5 * ((63 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH3)) = N3.frac (422234082025934591286287159200765648964942140129862367009063170031527) (((315 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (422234082025934591286287159200765648964942140129862367009063170031527 : Int) * ((315 * 2 ^ 222 : Nat) : Int) = (422234082025934591286287159200765648964942140129862367009063170031527 : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH3)) = q11EdgeS002G022082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P01AtanDown ^ 2) 2 3 q11EdgeS002G022082P01AtanH3 q11EdgeS002G022082P01AtanH2 q11EdgeS002G022082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e387b0b02de5e47 : q11EdgeS002G022082P01AtanH1 = N3.frac (2660988612068818110772554456124718428270071521242152279920574941118942044908863111966890621) (((63 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P01AtanH1_exact : hsum (-q11EdgeS002G022082P01AtanDown ^ 2) 1 5 = q11EdgeS002G022082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G022082P01AtanDown = N3.frac (12225231205) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12225231205 : Int) * (12225231205 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (149456278015705752025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P01AtanDown ^ 2) = (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) := pow_two q11EdgeS002G022082P01AtanDown
  have hBridge8 : (q11EdgeS002G022082P01AtanDown ^ 2) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P01AtanDown ^ 2)) = N3.frac (-149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P01AtanH1 = N3.frac (2660988612068818110772554456124718428270071521242152279920574941118942044908863111966890621) (((63 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6e387b0b02de5e47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P01AtanH2 = N3.frac (422234082025934591286287159200765648964942140129862367009063170031527) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7c05a3c7ed7b0fe5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-149456278015705752025 : Int) * (422234082025934591286287159200765648964942140129862367009063170031527 : Int) * (((63 * 2 ^ 296 : Nat) : Int) : Int) = (-12621106870194877454780509912590408109980745444389049039359398658683411030516314898818435 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH2) = N3.frac (-12621106870194877454780509912590408109980745444389049039359398658683411030516314898818435) (((63 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 296 : Nat) : Int) + (-12621106870194877454780509912590408109980745444389049039359398658683411030516314898818435 : Int) * 3) * (((63 * 2 ^ 296 : Nat) : Int) : Int) = (2660988612068818110772554456124718428270071521242152279920574941118942044908863111966890621 : Int) * 3 * ((63 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH2)) = N3.frac (2660988612068818110772554456124718428270071521242152279920574941118942044908863111966890621) (((63 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (2660988612068818110772554456124718428270071521242152279920574941118942044908863111966890621 : Int) * ((63 * 2 ^ 296 : Nat) : Int) = (2660988612068818110772554456124718428270071521242152279920574941118942044908863111966890621 : Int) * ((63 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH2)) = q11EdgeS002G022082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P01AtanDown ^ 2) 1 4 q11EdgeS002G022082P01AtanH2 q11EdgeS002G022082P01AtanH1 q11EdgeS002G022082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e07300dea7e5f6ab : q11EdgeS002G022082P01AtanH0 = N3.frac (151111477646103544935628612787026372868509074156707523989560968125480441458143189295016396034589208137892464914187) (((63 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P01AtanH0_exact : hsum (-q11EdgeS002G022082P01AtanDown ^ 2) 0 6 = q11EdgeS002G022082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G022082P01AtanDown = N3.frac (12225231205) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12225231205 : Int) * (12225231205 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (149456278015705752025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P01AtanDown ^ 2) = (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) := pow_two q11EdgeS002G022082P01AtanDown
  have hBridge8 : (q11EdgeS002G022082P01AtanDown ^ 2) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P01AtanDown ^ 2)) = N3.frac (-149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P01AtanH0 = N3.frac (151111477646103544935628612787026372868509074156707523989560968125480441458143189295016396034589208137892464914187) (((63 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e07300dea7e5f6ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P01AtanH1 = N3.frac (2660988612068818110772554456124718428270071521242152279920574941118942044908863111966890621) (((63 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6e387b0b02de5e47
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-149456278015705752025 : Int) * (2660988612068818110772554456124718428270071521242152279920574941118942044908863111966890621 : Int) * (((63 * 2 ^ 370 : Nat) : Int) : Int) = (-397701453801984261977559473047337441550958438466007509507787030005427170050430609713753749208990432103724257525 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH1) = N3.frac (-397701453801984261977559473047337441550958438466007509507787030005427170050430609713753749208990432103724257525) (((63 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 370 : Nat) : Int) + (-397701453801984261977559473047337441550958438466007509507787030005427170050430609713753749208990432103724257525 : Int) * 1) * (((63 * 2 ^ 370 : Nat) : Int) : Int) = (151111477646103544935628612787026372868509074156707523989560968125480441458143189295016396034589208137892464914187 : Int) * 1 * ((63 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH1)) = N3.frac (151111477646103544935628612787026372868509074156707523989560968125480441458143189295016396034589208137892464914187) (((63 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (151111477646103544935628612787026372868509074156707523989560968125480441458143189295016396034589208137892464914187 : Int) * ((63 * 2 ^ 370 : Nat) : Int) = (151111477646103544935628612787026372868509074156707523989560968125480441458143189295016396034589208137892464914187 : Int) * ((63 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P01AtanDown ^ 2)) * q11EdgeS002G022082P01AtanH1)) = q11EdgeS002G022082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P01AtanDown ^ 2) 0 5 q11EdgeS002G022082P01AtanH1 q11EdgeS002G022082P01AtanH0 q11EdgeS002G022082P01AtanH1_exact hBridge33
theorem q11EdgeS002G022082P01AtanP0_exact : (q11EdgeS002G022082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G022082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c067a031258f7bd0 : q11EdgeS002G022082P01AtanP1 = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P01AtanP1_exact : (q11EdgeS002G022082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G022082P01AtanP1 = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c067a031258f7bd0
  have hBridge2 : q11EdgeS002G022082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P01AtanDown = N3.frac (12225231205) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12225231205 : Int) * (12225231205 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (149456278015705752025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P01AtanDown ^ 2) = (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) := pow_two q11EdgeS002G022082P01AtanDown
  have hBridge10 : (q11EdgeS002G022082P01AtanDown ^ 2) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (149456278015705752025 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (149456278015705752025 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P01AtanP0 * (q11EdgeS002G022082P01AtanDown ^ 2)) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149456278015705752025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (149456278015705752025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P01AtanP0 * (q11EdgeS002G022082P01AtanDown ^ 2)) = q11EdgeS002G022082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P01AtanDown ^ 2) 0 q11EdgeS002G022082P01AtanP0 q11EdgeS002G022082P01AtanP1 q11EdgeS002G022082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e2bfecef670ed58e : q11EdgeS002G022082P01AtanP2 = N3.frac (22337179038307930481941596546670791600625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P01AtanP2_exact : (q11EdgeS002G022082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G022082P01AtanP2 = N3.frac (22337179038307930481941596546670791600625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e2bfecef670ed58e
  have hBridge2 : q11EdgeS002G022082P01AtanP1 = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c067a031258f7bd0
  have hBridge3 : q11EdgeS002G022082P01AtanDown = N3.frac (12225231205) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12225231205 : Int) * (12225231205 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (149456278015705752025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P01AtanDown ^ 2) = (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) := pow_two q11EdgeS002G022082P01AtanDown
  have hBridge10 : (q11EdgeS002G022082P01AtanDown ^ 2) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149456278015705752025 : Int) * (149456278015705752025 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (22337179038307930481941596546670791600625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P01AtanP1 * (q11EdgeS002G022082P01AtanDown ^ 2)) = N3.frac (22337179038307930481941596546670791600625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22337179038307930481941596546670791600625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (22337179038307930481941596546670791600625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P01AtanP1 * (q11EdgeS002G022082P01AtanDown ^ 2)) = q11EdgeS002G022082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P01AtanDown ^ 2) 1 q11EdgeS002G022082P01AtanP1 q11EdgeS002G022082P01AtanP2 q11EdgeS002G022082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d911e0f52ef1ce6a : q11EdgeS002G022082P01AtanP3 = N3.frac (3338431640435944902627429564983383259837682765939869085015625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P01AtanP3_exact : (q11EdgeS002G022082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G022082P01AtanP3 = N3.frac (3338431640435944902627429564983383259837682765939869085015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d911e0f52ef1ce6a
  have hBridge2 : q11EdgeS002G022082P01AtanP2 = N3.frac (22337179038307930481941596546670791600625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e2bfecef670ed58e
  have hBridge3 : q11EdgeS002G022082P01AtanDown = N3.frac (12225231205) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12225231205 : Int) * (12225231205 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (149456278015705752025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P01AtanDown ^ 2) = (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) := pow_two q11EdgeS002G022082P01AtanDown
  have hBridge10 : (q11EdgeS002G022082P01AtanDown ^ 2) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22337179038307930481941596546670791600625 : Int) * (149456278015705752025 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3338431640435944902627429564983383259837682765939869085015625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P01AtanP2 * (q11EdgeS002G022082P01AtanDown ^ 2)) = N3.frac (3338431640435944902627429564983383259837682765939869085015625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3338431640435944902627429564983383259837682765939869085015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3338431640435944902627429564983383259837682765939869085015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P01AtanP2 * (q11EdgeS002G022082P01AtanDown ^ 2)) = q11EdgeS002G022082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P01AtanDown ^ 2) 2 q11EdgeS002G022082P01AtanP2 q11EdgeS002G022082P01AtanP3 q11EdgeS002G022082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2806fa45997282a4 : q11EdgeS002G022082P01AtanP4 = N3.frac (498949567389423202056868957026804773573629591066664792526168584253969049500390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P01AtanP4_exact : (q11EdgeS002G022082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G022082P01AtanP4 = N3.frac (498949567389423202056868957026804773573629591066664792526168584253969049500390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2806fa45997282a4
  have hBridge2 : q11EdgeS002G022082P01AtanP3 = N3.frac (3338431640435944902627429564983383259837682765939869085015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d911e0f52ef1ce6a
  have hBridge3 : q11EdgeS002G022082P01AtanDown = N3.frac (12225231205) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12225231205 : Int) * (12225231205 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (149456278015705752025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P01AtanDown ^ 2) = (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) := pow_two q11EdgeS002G022082P01AtanDown
  have hBridge10 : (q11EdgeS002G022082P01AtanDown ^ 2) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3338431640435944902627429564983383259837682765939869085015625 : Int) * (149456278015705752025 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (498949567389423202056868957026804773573629591066664792526168584253969049500390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P01AtanP3 * (q11EdgeS002G022082P01AtanDown ^ 2)) = N3.frac (498949567389423202056868957026804773573629591066664792526168584253969049500390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (498949567389423202056868957026804773573629591066664792526168584253969049500390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (498949567389423202056868957026804773573629591066664792526168584253969049500390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P01AtanP3 * (q11EdgeS002G022082P01AtanDown ^ 2)) = q11EdgeS002G022082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P01AtanDown ^ 2) 3 q11EdgeS002G022082P01AtanP3 q11EdgeS002G022082P01AtanP4 q11EdgeS002G022082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f184f1933f17feb4 : q11EdgeS002G022082P01AtanP5 = N3.frac (74571145259569746524660886070254841477930814683319469201098566678341697973164299872071835296884765625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P01AtanP5_exact : (q11EdgeS002G022082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G022082P01AtanP5 = N3.frac (74571145259569746524660886070254841477930814683319469201098566678341697973164299872071835296884765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f184f1933f17feb4
  have hBridge2 : q11EdgeS002G022082P01AtanP4 = N3.frac (498949567389423202056868957026804773573629591066664792526168584253969049500390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2806fa45997282a4
  have hBridge3 : q11EdgeS002G022082P01AtanDown = N3.frac (12225231205) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12225231205 : Int) * (12225231205 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (149456278015705752025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P01AtanDown ^ 2) = (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) := pow_two q11EdgeS002G022082P01AtanDown
  have hBridge10 : (q11EdgeS002G022082P01AtanDown ^ 2) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (498949567389423202056868957026804773573629591066664792526168584253969049500390625 : Int) * (149456278015705752025 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (74571145259569746524660886070254841477930814683319469201098566678341697973164299872071835296884765625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P01AtanP4 * (q11EdgeS002G022082P01AtanDown ^ 2)) = N3.frac (74571145259569746524660886070254841477930814683319469201098566678341697973164299872071835296884765625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74571145259569746524660886070254841477930814683319469201098566678341697973164299872071835296884765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (74571145259569746524660886070254841477930814683319469201098566678341697973164299872071835296884765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P01AtanP4 * (q11EdgeS002G022082P01AtanDown ^ 2)) = q11EdgeS002G022082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P01AtanDown ^ 2) 4 q11EdgeS002G022082P01AtanP4 q11EdgeS002G022082P01AtanP5 q11EdgeS002G022082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_63e4fd73440f72b6 : q11EdgeS002G022082P01AtanP6 = N3.frac (11145125817863834112646307941350764542607757972884742437254269774006852337102242787939696250474921533374358133906494140625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P01AtanP6_exact : (q11EdgeS002G022082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G022082P01AtanP6 = N3.frac (11145125817863834112646307941350764542607757972884742437254269774006852337102242787939696250474921533374358133906494140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_63e4fd73440f72b6
  have hBridge2 : q11EdgeS002G022082P01AtanP5 = N3.frac (74571145259569746524660886070254841477930814683319469201098566678341697973164299872071835296884765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f184f1933f17feb4
  have hBridge3 : q11EdgeS002G022082P01AtanDown = N3.frac (12225231205) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12225231205 : Int) * (12225231205 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (149456278015705752025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P01AtanDown ^ 2) = (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanDown) := pow_two q11EdgeS002G022082P01AtanDown
  have hBridge10 : (q11EdgeS002G022082P01AtanDown ^ 2) = N3.frac (149456278015705752025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74571145259569746524660886070254841477930814683319469201098566678341697973164299872071835296884765625 : Int) * (149456278015705752025 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (11145125817863834112646307941350764542607757972884742437254269774006852337102242787939696250474921533374358133906494140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P01AtanP5 * (q11EdgeS002G022082P01AtanDown ^ 2)) = N3.frac (11145125817863834112646307941350764542607757972884742437254269774006852337102242787939696250474921533374358133906494140625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11145125817863834112646307941350764542607757972884742437254269774006852337102242787939696250474921533374358133906494140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (11145125817863834112646307941350764542607757972884742437254269774006852337102242787939696250474921533374358133906494140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P01AtanP5 * (q11EdgeS002G022082P01AtanDown ^ 2)) = q11EdgeS002G022082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P01AtanDown ^ 2) 5 q11EdgeS002G022082P01AtanP5 q11EdgeS002G022082P01AtanP6 q11EdgeS002G022082P01AtanP5_exact hBridge19
def q11EdgeS002G022082P01AtanSeries : QI := ⟨((453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445 : Rat) / (819 * 2 ^ 481)), ((453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283 : Rat) / (819 * 2 ^ 481))⟩
def q11EdgeS002G022082P01AtanShifted : QI := ⟨((453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445 : Rat) / (819 * 2 ^ 481)), ((453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283 : Rat) / (819 * 2 ^ 481))⟩
def q11EdgeS002G022082P01AtanPositive : QI := ⟨((722742207809057214135626426982269212587225364374207523554964966760545595307049741379872762213076010279909393667404091391025661528247715094227031768924070907930149 : Rat) / (78105926513671875 * 2 ^ 481)), ((722742207809502370223004332832902143217460963706065973307116863752274817801382990708473966191157707592068107390964849720111180050327817582130188217175162965793243 : Rat) / (78105926513671875 * 2 ^ 481))⟩
def q11EdgeS002G022082P01AtanValue : QI := ⟨((814781849923 : Rat) / 549755813888), ((203695462481 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_024fdc2705bf0387 : q11EdgeS002G022082P01AtanSeries.lo = N3.frac (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445) (((819 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39b88008710d47bf : q11EdgeS002G022082P01AtanSeries.hi = N3.frac (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283) (((819 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P01AtanSeries_exact : atser q11EdgeS002G022082P01AtanRatio = q11EdgeS002G022082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082P01AtanRatio q11EdgeS002G022082P01AtanDown q11EdgeS002G022082P01AtanUp q11EdgeS002G022082P01AtanH0 q11EdgeS002G022082P01AtanP6 q11EdgeS002G022082P01AtanSeries
    q11EdgeS002G022082P01AtanDown_exact q11EdgeS002G022082P01AtanUp_exact q11EdgeS002G022082P01AtanH0_exact q11EdgeS002G022082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P01AtanDown = N3.frac (12225231205) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G022082P01AtanUp = N3.frac (97801849641) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G022082P01AtanH0 = N3.frac (151111477646103544935628612787026372868509074156707523989560968125480441458143189295016396034589208137892464914187) (((63 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e07300dea7e5f6ab
  have hBridge7 : q11EdgeS002G022082P01AtanP6 = N3.frac (11145125817863834112646307941350764542607757972884742437254269774006852337102242787939696250474921533374358133906494140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_63e4fd73440f72b6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (12225231205 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12225231205 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G022082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (12225231205 : Int) * (151111477646103544935628612787026372868509074156707523989560968125480441458143189295016396034589208137892464914187 : Int) * (((63 * 2 ^ 407 : Nat) : Int) : Int) = (1847372751952805004208166633334816832750062495206239882335466841777633848531267819127656395788698246683602905003286559605335 : Int) * 137438953472 * ((63 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanH0) = N3.frac (1847372751952805004208166633334816832750062495206239882335466841777633848531267819127656395788698246683602905003286559605335) (((63 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12225231205 : Int) * (11145125817863834112646307941350764542607757972884742437254269774006852337102242787939696250474921533374358133906494140625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (136251739932200091234867128972640676536895914845198097112308653360676869075369517806606572259527506799734652005479240720118408203125 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanP6) = N3.frac (136251739932200091234867128972640676536895914845198097112308653360676869075369517806606572259527506799734652005479240720118408203125) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (136251739932200091234867128972640676536895914845198097112308653360676869075369517806606572259527506799734652005479240720118408203125 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (136251739932200091234867128972640676536895914845198097112308653360676869075369517806606572259527506799734652005479240720118408203125 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanP6) / (13 : Rat)) = N3.frac (136251739932200091234867128972640676536895914845198097112308653360676869075369517806606572259527506799734652005479240720118408203125) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((1847372751952805004208166633334816832750062495206239882335466841777633848531267819127656395788698246683602905003286559605335 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (136251739932200091234867128972640676536895914845198097112308653360676869075369517806606572259527506799734652005479240720118408203125 : Int) * ((63 * 2 ^ 407 : Nat) : Int)) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445 : Int) * ((63 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanH0) - ((q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanP6) / (13 : Rat))) = N3.frac (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((1847372751952805004208166633334816832750062495206239882335466841777633848531267819127656395788698246683602905003286559605335 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (136251739932200091234867128972640676536895914845198097112308653360676869075369517806606572259527506799734652005479240720118408203125 : Int) * ((63 * 2 ^ 407 : Nat) : Int)) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (453646500589815017868555076600110108205687967327483126597503380958084813164180270352862566011026581426899508489705375151266516556937729729543541195 : Int) * ((63 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanH0) + ((q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanP6) / (13 : Rat))) = N3.frac (453646500589815017868555076600110108205687967327483126597503380958084813164180270352862566011026581426899508489705375151266516556937729729543541195) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((97801849641 : Int) * 137438953472 - (12225231205 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G022082P01AtanUp - q11EdgeS002G022082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((453646500589815017868555076600110108205687967327483126597503380958084813164180270352862566011026581426899508489705375151266516556937729729543541195 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 481 : Nat) : Int)) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283 : Int) * ((819 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanH0) + ((q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P01AtanUp - q11EdgeS002G022082P01AtanDown)) = N3.frac (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G022082P01AtanSeries.lo = N3.frac (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_024fdc2705bf0387
  have hBridge52 : q11EdgeS002G022082P01AtanSeries.hi = N3.frac (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_39b88008710d47bf
  have hInt53 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445 : Int) * ((819 * 2 ^ 481 : Nat) : Int) = (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445 : Int) * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanH0) - ((q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanP6) / (13 : Rat))) = q11EdgeS002G022082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283 : Int) * ((819 * 2 ^ 481 : Nat) : Int) = (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283 : Int) * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanH0) + ((q11EdgeS002G022082P01AtanDown * q11EdgeS002G022082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P01AtanUp - q11EdgeS002G022082P01AtanDown)) = q11EdgeS002G022082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_58f096bcc3191744 : q11EdgeS002G022082P01AtanShifted.lo = N3.frac (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445) (((819 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_665f582335ec12a2 : q11EdgeS002G022082P01AtanShifted.hi = N3.frac (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283) (((819 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P01AtanShifted_exact : atanS q11EdgeS002G022082P01AtanReduced = q11EdgeS002G022082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082P01AtanReduced q11EdgeS002G022082P01AtanRatio q11EdgeS002G022082P01AtanIndex q11EdgeS002G022082P01AtanSeries q11EdgeS002G022082P01AtanShifted
    q11EdgeS002G022082P01AtanIndex_exact q11EdgeS002G022082P01AtanRatio_exact q11EdgeS002G022082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P01AtanSeries.lo = N3.frac (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_024fdc2705bf0387
  have hBridge5 : q11EdgeS002G022082P01AtanSeries.hi = N3.frac (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_39b88008710d47bf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 481 : Nat) : Int) + (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445 : Int) * 1) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445 : Int) * 1 * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G022082P01AtanSeries.lo) = N3.frac (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 481 : Nat) : Int) + (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283 : Int) * 1) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283 : Int) * 1 * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G022082P01AtanSeries.hi) = N3.frac (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G022082P01AtanShifted.lo = N3.frac (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_58f096bcc3191744
  have hBridge17 : q11EdgeS002G022082P01AtanShifted.hi = N3.frac (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_665f582335ec12a2
  have hInt18 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445 : Int) * ((819 * 2 ^ 481 : Nat) : Int) = (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445 : Int) * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G022082P01AtanSeries.lo) = q11EdgeS002G022082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283 : Int) * ((819 * 2 ^ 481 : Nat) : Int) = (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283 : Int) * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G022082P01AtanSeries.hi) = q11EdgeS002G022082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G022082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ea421513d80e46b8 : q11EdgeS002G022082P01AtanPositive.lo = N3.frac (722742207809057214135626426982269212587225364374207523554964966760545595307049741379872762213076010279909393667404091391025661528247715094227031768924070907930149) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe55679c610a0cf5 : q11EdgeS002G022082P01AtanPositive.hi = N3.frac (722742207809502370223004332832902143217460963706065973307116863752274817801382990708473966191157707592068107390964849720111180050327817582130188217175162965793243) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G022082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P01AtanPositive_exact : atanP q11EdgeS002G022082P01AtanMagnitude = q11EdgeS002G022082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082P01AtanMagnitude q11EdgeS002G022082P01AtanReduced q11EdgeS002G022082P01AtanShifted q11EdgeS002G022082P01AtanPositive
    q11EdgeS002G022082P01AtanReduced_exact q11EdgeS002G022082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P01AtanMagnitude = N3.frac (5070351374823713232607) (451009093725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (451009093725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451009093724999999999 rfl
  have hInt7 : (1 : Int) * 451009093725000000000 < (5070351374823713232607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619342281098713232606 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082P01AtanShifted.lo = N3.frac (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_58f096bcc3191744
  have hBridge24 : q11EdgeS002G022082P01AtanShifted.hi = N3.frac (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_665f582335ec12a2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 481 : Nat) : Int) - (453646500594465650018540248813859297257721371340261503741276142609417160610500142047900635536059006977950855053723066598106610304809330032151630283 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) = (722742207809057214135626426982269212587225364374207523554964966760545595307049741379872762213076010279909393667404091391025661528247715094227031768924070907930149 : Int) * 100000000000000000000 * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P01AtanShifted.hi) = N3.frac (722742207809057214135626426982269212587225364374207523554964966760545595307049741379872762213076010279909393667404091391025661528247715094227031768924070907930149) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 481 : Nat) : Int) - (453646500589797850149323619388614514947437414602239477712232885997848662273856825067359069451782948998794808023848608585113826172606994810109947445 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) = (722742207809502370223004332832902143217460963706065973307116863752274817801382990708473966191157707592068107390964849720111180050327817582130188217175162965793243 : Int) * 200000000000000000000 * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P01AtanShifted.lo) = N3.frac (722742207809502370223004332832902143217460963706065973307116863752274817801382990708473966191157707592068107390964849720111180050327817582130188217175162965793243) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082P01AtanPositive.lo = N3.frac (722742207809057214135626426982269212587225364374207523554964966760545595307049741379872762213076010279909393667404091391025661528247715094227031768924070907930149) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ea421513d80e46b8
  have hBridge46 : q11EdgeS002G022082P01AtanPositive.hi = N3.frac (722742207809502370223004332832902143217460963706065973307116863752274817801382990708473966191157707592068107390964849720111180050327817582130188217175162965793243) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fe55679c610a0cf5
  have hInt47 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (722742207809057214135626426982269212587225364374207523554964966760545595307049741379872762213076010279909393667404091391025661528247715094227031768924070907930149 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) = (722742207809057214135626426982269212587225364374207523554964966760545595307049741379872762213076010279909393667404091391025661528247715094227031768924070907930149 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P01AtanShifted.hi) = q11EdgeS002G022082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (722742207809502370223004332832902143217460963706065973307116863752274817801382990708473966191157707592068107390964849720111180050327817582130188217175162965793243 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) = (722742207809502370223004332832902143217460963706065973307116863752274817801382990708473966191157707592068107390964849720111180050327817582130188217175162965793243 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P01AtanShifted.lo) = q11EdgeS002G022082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082P01AtanValue_exact : atanI q11EdgeS002G022082P01AtanArgument = q11EdgeS002G022082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082P01AtanArgument q11EdgeS002G022082P01AtanMagnitude q11EdgeS002G022082P01AtanPositive q11EdgeS002G022082P01AtanValue
    q11EdgeS002G022082P01AtanMagnitude_exact q11EdgeS002G022082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P01AtanArgument = N3.frac (5070351374823713232607) (451009093725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (451009093725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451009093724999999999 rfl
  have hInt7 : (0 : Int) * 451009093725000000000 ≤ (5070351374823713232607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5070351374823713232607 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P01AtanPositive.lo = N3.frac (722742207809057214135626426982269212587225364374207523554964966760545595307049741379872762213076010279909393667404091391025661528247715094227031768924070907930149) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ea421513d80e46b8
  have hBridge10 : q11EdgeS002G022082P01AtanPositive.hi = N3.frac (722742207809502370223004332832902143217460963706065973307116863752274817801382990708473966191157707592068107390964849720111180050327817582130188217175162965793243) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fe55679c610a0cf5
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1629563699846 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) ≤ (722742207809057214135626426982269212587225364374207523554964966760545595307049741379872762213076010279909393667404091391025661528247715094227031768924070907930149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 346548812453857227432574680698864670509569311450302759953087624758104805940429692611460445934867450906241351467512759268975937551824080686365096126724353896218624 rfl
  have hInt13 : (722742207809057214135626426982269212587225364374207523554964966760545595307049741379872762213076010279909393667404091391025661528247715094227031768924070907930149 : Int) * 1099511627776 < ((1629563699846 : Int)+1) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 141105313276427966487852285243633194100740647740563972177659130829125772309194186416579619527054226564900131188667054907845178338933881667503703873275646103781375 rfl
  have hBridge14 : (rdn q11EdgeS002G022082P01AtanPositive.lo) = N3.frac (1629563699846) 1099511627776 := root129_rdn_cert (1629563699846 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1629563699848 : Int)-1) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) < (722742207809502370223004332832902143217460963706065973307116863752274817801382990708473966191157707592068107390964849720111180050327817582130188217175162965793243 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 348348980970848582999635191876000189653881454467872048004815902942100132780374712677434018077497096089779342061101300813446105596373013797445233037400417991917567 rfl
  have hInt17 : (722742207809502370223004332832902143217460963706065973307116863752274817801382990708473966191157707592068107390964849720111180050327817582130188217175162965793243 : Int) * 1099511627776 ≤ (1629563699848 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 139305144759436610920791774066497674956428504722994684125930852645130445469249166350606047384424581381362140595078513363375010294384948556423566962599582008082432 rfl
  have hBridge18 : (rup q11EdgeS002G022082P01AtanPositive.hi) = N3.frac (1629563699848) 1099511627776 := root129_rup_cert (1629563699848 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082P01AtanValue.lo = N3.frac (814781849923) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G022082P01AtanValue.hi = N3.frac (203695462481) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1629563699846 : Int) * 549755813888 = (814781849923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082P01AtanPositive.lo) = q11EdgeS002G022082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1629563699848 : Int) * 137438953472 = (203695462481 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082P01AtanPositive.hi) = q11EdgeS002G022082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082P01 : EV := ⟨⟨((-361897511957 : Rat) / 1099511627776), ((-180948755977 : Rat) / 549755813888)⟩, ⟨((1550032033047 : Rat) / 2199023255552), ((1550032033049 : Rat) / 2199023255552)⟩, ⟨((814781849923 : Rat) / 549755813888), ((203695462481 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G022082P01AtU_exact : edge q11EdgeS002G022082P01U q11EdgeS002G022082Y = q11EdgeS002G022082P01 := by
  refine q11Edge082_exact q11EdgeS002G022082P01U q11EdgeS002G022082Y q11EdgeS002G022082P01LogArgument q11EdgeS002G022082P01AtanArgument q11EdgeS002G022082P01LogValue q11EdgeS002G022082P01AtanValue q11EdgeS002G022082P01
    q11EdgeS002G022082P01LogArgument_exact q11EdgeS002G022082P01AtanArgument_exact q11EdgeS002G022082P01LogValue_exact q11EdgeS002G022082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P01U = N3.frac (5070351374823713232607) (2515515280229030402500) := rfl
  have hBridge5 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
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
  have hInt17 : 0 < (2515515280229030402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2515515280229030402499 rfl
  have hInt18 : (0 : Int) * 2515515280229030402500 ≤ (5070351374823713232607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5070351374823713232607 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082P01LogValue.lo = N3.frac (1550032033047) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G022082P01LogValue.hi = N3.frac (1550032033049) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1550032033047 : Int) * (2199023255552 : Int) = (1550032033047 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P01LogValue.lo) = N3.frac (1550032033047) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1550032033049 : Int) * (2199023255552 : Int) = (1550032033049 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P01LogValue.hi) = N3.frac (1550032033049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082P01AtanValue.lo = N3.frac (814781849923) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G022082P01AtanValue.hi = N3.frac (203695462481) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1550032033047 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-648991222505 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P01LogValue.lo) - (1 : Rat)) = N3.frac (-648991222505) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1106335320184008803177186983936000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5070351374823713232607 : Int) * (-648991222505 : Int) * (1106335320184008803177186983936000 : Int) = (-658122707455349825938632471644107 : Int) * 2515515280229030402500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P01LogValue.lo) - (1 : Rat))) = N3.frac (-658122707455349825938632471644107) (1106335320184008803177186983936000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4321622344468784387410886656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (814781849923 : Int) * (4321622344468784387410886656 : Int) = (1148356324116722471978671875 : Int) * 1006206112091612161 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082P01AtanValue.lo) = N3.frac (1148356324116722471978671875) (4321622344468784387410886656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1106335320184008803177186983936000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4321622344468784387410886656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1106335320184008803177186983936000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-658122707455349825938632471644107 : Int) * 4321622344468784387410886656 + (1148356324116722471978671875 : Int) * 1106335320184008803177186983936000) * (1106335320184008803177186983936000 : Int) = (-364143488481468873112092471644107 : Int) * 1106335320184008803177186983936000 * 4321622344468784387410886656 := rfl
  have hBridge57 : ((q11EdgeS002G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P01AtanValue.lo)) = N3.frac (-364143488481468873112092471644107) (1106335320184008803177186983936000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1550032033049 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-648991222503 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P01LogValue.hi) - (1 : Rat)) = N3.frac (-648991222503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5070351374823713232607 : Int) * (-648991222503 : Int) * (5531676600920044015885934919680000 : Int) = (-3290613537266608426943514931755321 : Int) * 2515515280229030402500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3290613537266608426943514931755321) (5531676600920044015885934919680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1080405586117196096852721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (203695462481 : Int) * (1080405586117196096852721664 : Int) = (287089081029532968849140625 : Int) * 1006206112091612161 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082P01AtanValue.hi) = N3.frac (287089081029532968849140625) (1080405586117196096852721664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080405586117196096852721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3290613537266608426943514931755321 : Int) * 1080405586117196096852721664 + (287089081029532968849140625 : Int) * 5531676600920044015885934919680000) * (5531676600920044015885934919680000 : Int) = (-1820717442395399626435914931755321 : Int) * 5531676600920044015885934919680000 * 1080405586117196096852721664 := rfl
  have hBridge77 : ((q11EdgeS002G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P01AtanValue.hi)) = N3.frac (-1820717442395399626435914931755321) (5531676600920044015885934919680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1106335320184008803177186983936000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-361897511957 : Int) * 1106335320184008803177186983936000 ≤ (-364143488481468873112092471644107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 452802201056093701756116394835968 rfl
  have hInt80 : (-364143488481468873112092471644107 : Int) * 1099511627776 < ((-361897511957 : Int)+1) * 1106335320184008803177186983936000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 653533119127915101421070589100031 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P01AtanValue.lo))) = N3.frac (-361897511957) 1099511627776 := root129_rdn_cert (-361897511957 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5531676600920044015885934919680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-361897511954 : Int)-1) * 5531676600920044015885934919680000 < (-1820717442395399626435914931755321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4334037361631194549087819115003903 rfl
  have hInt84 : (-1820717442395399626435914931755321 : Int) * 1099511627776 ≤ (-361897511954 : Int) * 5531676600920044015885934919680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1197639239288849466798115804676096 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P01AtanValue.hi))) = N3.frac (-361897511954) 1099511627776 := root129_rup_cert (-361897511954 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082P01.g.lo = N3.frac (-361897511957) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-361897511957 : Int) * 1099511627776 = (-361897511957 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P01AtanValue.lo))) = q11EdgeS002G022082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082P01.g.hi = N3.frac (-180948755977) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-361897511954 : Int) * 549755813888 = (-180948755977 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P01AtanValue.hi))) = q11EdgeS002G022082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082P01.l.lo = N3.frac (1550032033047) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1550032033047 : Int) * 2199023255552 = (1550032033047 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P01LogValue.lo) = q11EdgeS002G022082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082P01.l.hi = N3.frac (1550032033049) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1550032033049 : Int) * 2199023255552 = (1550032033049 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P01LogValue.hi) = q11EdgeS002G022082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082P01.a.lo = N3.frac (814781849923) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (814781849923 : Int) * 549755813888 = (814781849923 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G022082P01AtanValue.lo = q11EdgeS002G022082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082P01.a.hi = N3.frac (203695462481) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (203695462481 : Int) * 137438953472 = (203695462481 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G022082P01AtanValue.hi = q11EdgeS002G022082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082P01_exact : edge (q11EdgeS002G022082X - pinnedEdge 1) q11EdgeS002G022082Y = q11EdgeS002G022082P01 := by
  rw [q11EdgeS002G022082P01U_exact]
  exact q11EdgeS002G022082P01AtU_exact

end Li2Lean.P0.Q11Data
end
