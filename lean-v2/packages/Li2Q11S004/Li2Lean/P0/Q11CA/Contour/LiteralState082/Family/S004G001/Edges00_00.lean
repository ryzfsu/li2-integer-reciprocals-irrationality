/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G001.Coordinates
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
def q11EdgeS004G001082P00U : Rat := ((10646429219437783111479 : Rat) / 5338757572619232605000)
def q11EdgeS004G001082P00LogArgument : Rat := ((122228848057361192299863673862498234541567441 : Rat) / 28502332419199200701929519139095086025000000)
def q11EdgeS004G001082P00AtanArgument : Rat := ((3548809739812594370493 : Rat) / 993444788650000000000)
theorem q11EdgeS004G001082P00U_exact : q11EdgeS004G001082X - pinnedEdge 0 = q11EdgeS004G001082P00U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11981118612592591262729 : Int) * 32 - (8 : Int) * 5338757572619232605000) * (5338757572619232605000 : Int) = (10646429219437783111479 : Int) * 5338757572619232605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G001082X - pinnedEdge 0) = N3.frac (10646429219437783111479) (5338757572619232605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082P00U = N3.frac (10646429219437783111479) (5338757572619232605000) := rfl
  have hInt9 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10646429219437783111479 : Int) * 5338757572619232605000 = (10646429219437783111479 : Int) * 5338757572619232605000 := rfl
  have hBridge12 : (q11EdgeS004G001082X - pinnedEdge 0) = q11EdgeS004G001082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G001082P00LogArgument_exact : q11EdgeS004G001082P00U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082P00LogArgument := by
  have hBridge1 : q11EdgeS004G001082P00U = N3.frac (10646429219437783111479) (5338757572619232605000) := rfl
  have hInt2 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10646429219437783111479 : Int) * (10646429219437783111479 : Int) * (28502332419199200701929519139095086025000000 : Int) = (113346455124498603780461173862498234541567441 : Int) * 5338757572619232605000 * 5338757572619232605000 := rfl
  have hBridge6 : (q11EdgeS004G001082P00U * q11EdgeS004G001082P00U) = N3.frac (113346455124498603780461173862498234541567441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P00U ^ 2) = (q11EdgeS004G001082P00U * q11EdgeS004G001082P00U) := pow_two q11EdgeS004G001082P00U
  have hBridge8 : (q11EdgeS004G001082P00U ^ 2) = N3.frac (113346455124498603780461173862498234541567441) (28502332419199200701929519139095086025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt10 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596066873190000000 : Int) * (596066873190000000 : Int) * (1140093296767968028077180765563803441 : Int) = (355295717314503540776100000000000000 : Int) * 1067751514523846521 * 1067751514523846521 := rfl
  have hBridge14 : (q11EdgeS004G001082Y * q11EdgeS004G001082Y) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G001082Y ^ 2) = (q11EdgeS004G001082Y * q11EdgeS004G001082Y) := pow_two q11EdgeS004G001082Y
  have hBridge16 : (q11EdgeS004G001082Y ^ 2) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := hBridge15.trans hBridge14
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((113346455124498603780461173862498234541567441 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 28502332419199200701929519139095086025000000) * (28502332419199200701929519139095086025000000 : Int) = (122228848057361192299863673862498234541567441 : Int) * 28502332419199200701929519139095086025000000 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082P00U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (122228848057361192299863673862498234541567441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082P00LogArgument = N3.frac (122228848057361192299863673862498234541567441) (28502332419199200701929519139095086025000000) := rfl
  have hInt23 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122228848057361192299863673862498234541567441 : Int) * 28502332419199200701929519139095086025000000 = (122228848057361192299863673862498234541567441 : Int) * 28502332419199200701929519139095086025000000 := rfl
  have hBridge26 : ((q11EdgeS004G001082P00U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082P00AtanArgument_exact : q11EdgeS004G001082P00U / q11EdgeS004G001082Y = q11EdgeS004G001082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G001082P00U = N3.frac (10646429219437783111479) (5338757572619232605000) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10646429219437783111479 : Int) * 1067751514523846521 * (993444788650000000000 : Int) = (3548809739812594370493 : Int) * 5338757572619232605000 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082P00U / q11EdgeS004G001082Y) = N3.frac (3548809739812594370493) (993444788650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082P00AtanArgument = N3.frac (3548809739812594370493) (993444788650000000000) := rfl
  have hInt10 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3548809739812594370493 : Int) * 993444788650000000000 = (3548809739812594370493 : Int) * 993444788650000000000 := rfl
  have hBridge13 : (q11EdgeS004G001082P00U / q11EdgeS004G001082Y) = q11EdgeS004G001082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082P00LogK : Int := 2
def q11EdgeS004G001082P00LogDown : Rat := ((589390535273 : Rat) / 549755813888)
def q11EdgeS004G001082P00LogUp : Rat := ((1178781070547 : Rat) / 1099511627776)
def q11EdgeS004G001082P00LogY : Rat := ((39634721385 : Rat) / 1139146349161)
theorem q11EdgeS004G001082P00LogK_exact : logRed q11EdgeS004G001082P00LogArgument = q11EdgeS004G001082P00LogK := by
  have hBridge1 : q11EdgeS004G001082P00LogArgument = N3.frac (122228848057361192299863673862498234541567441) (28502332419199200701929519139095086025000000) := rfl
  have hInt2 : (28502332419199200701929519139095086025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9537844482249689787490222601453322740637839 : Int) * 122228848057361192299863673862498234541567441 + (40901906793787663669562318868202374448218607 : Int) * 28502332419199200701929519139095086025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082P00LogArgument.num = (122228848057361192299863673862498234541567441 : Int) ∧ q11EdgeS004G001082P00LogArgument.den = (28502332419199200701929519139095086025000000 : Nat) := N3.canonical hInt2 (-9537844482249689787490222601453322740637839) (40901906793787663669562318868202374448218607) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 122228848057361192299863673862498234541567441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (122228848057361192299863673862498234541567441 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 122228848057361192299863673862498234541567441 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28502332419199200701929519139095086025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28502332419199200701929519139095086025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28502332419199200701929519139095086025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (114009329676796802807718076556380344100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122228848057361192299863673862498234541567441 : Int) * 1 * (114009329676796802807718076556380344100000000 : Int) = (122228848057361192299863673862498234541567441 : Int) * 28502332419199200701929519139095086025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G001082P00LogArgument / pow2z (2 : Int)) = N3.frac (122228848057361192299863673862498234541567441) (114009329676796802807718076556380344100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (114009329676796802807718076556380344100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114009329676796802807718076556380344099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (122228848057361192299863673862498234541567441 : Int) * 3 ≤ (4 : Int) * 114009329676796802807718076556380344100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89350774535103634331281284638026672775297677 rfl
  have hBridge42 : (q11EdgeS004G001082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (114009329676796802807718076556380344100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114009329676796802807718076556380344099999999 rfl
  have hInt45 : (2 : Int) * 114009329676796802807718076556380344100000000 ≤ (122228848057361192299863673862498234541567441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138667884818489971284154868474734015424702323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G001082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G001082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 122228848057361192299863673862498234541567441 : Int) - (Nat.log2 28502332419199200701929519139095086025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G001082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G001082P00LogDown_exact : rdn (q11EdgeS004G001082P00LogArgument / pow2z q11EdgeS004G001082P00LogK) = q11EdgeS004G001082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G001082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P00LogArgument = N3.frac (122228848057361192299863673862498234541567441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (114009329676796802807718076556380344100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122228848057361192299863673862498234541567441 : Int) * 1 * (114009329676796802807718076556380344100000000 : Int) = (122228848057361192299863673862498234541567441 : Int) * 28502332419199200701929519139095086025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P00LogArgument / pow2z q11EdgeS004G001082P00LogK) = N3.frac (122228848057361192299863673862498234541567441) (114009329676796802807718076556380344100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (114009329676796802807718076556380344100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1178781070546 : Int) * 114009329676796802807718076556380344100000000 ≤ (122228848057361192299863673862498234541567441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88196575003292276961011917775191309792841216 rfl
  have hInt18 : (122228848057361192299863673862498234541567441 : Int) * 1099511627776 < ((1178781070546 : Int)+1) * 114009329676796802807718076556380344100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25812754673504525846706158781189034307158783 rfl
  have hBridge19 : (rdn (q11EdgeS004G001082P00LogArgument / pow2z q11EdgeS004G001082P00LogK)) = N3.frac (1178781070546) 1099511627776 := root129_rdn_cert (1178781070546 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P00LogDown = N3.frac (589390535273) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1178781070546 : Int) * 549755813888 = (589390535273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G001082P00LogArgument / pow2z q11EdgeS004G001082P00LogK)) = q11EdgeS004G001082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P00LogUp_exact : rup (q11EdgeS004G001082P00LogArgument / pow2z q11EdgeS004G001082P00LogK) = q11EdgeS004G001082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G001082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P00LogArgument = N3.frac (122228848057361192299863673862498234541567441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (114009329676796802807718076556380344100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122228848057361192299863673862498234541567441 : Int) * 1 * (114009329676796802807718076556380344100000000 : Int) = (122228848057361192299863673862498234541567441 : Int) * 28502332419199200701929519139095086025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P00LogArgument / pow2z q11EdgeS004G001082P00LogK) = N3.frac (122228848057361192299863673862498234541567441) (114009329676796802807718076556380344100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (114009329676796802807718076556380344100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1178781070547 : Int)-1) * 114009329676796802807718076556380344100000000 < (122228848057361192299863673862498234541567441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88196575003292276961011917775191309792841215 rfl
  have hInt18 : (122228848057361192299863673862498234541567441 : Int) * 1099511627776 ≤ (1178781070547 : Int) * 114009329676796802807718076556380344100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25812754673504525846706158781189034307158784 rfl
  have hBridge19 : (rup (q11EdgeS004G001082P00LogArgument / pow2z q11EdgeS004G001082P00LogK)) = N3.frac (1178781070547) 1099511627776 := root129_rup_cert (1178781070547 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P00LogUp = N3.frac (1178781070547) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1178781070547 : Int) * 1099511627776 = (1178781070547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G001082P00LogArgument / pow2z q11EdgeS004G001082P00LogK)) = q11EdgeS004G001082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P00LogY_exact : logCoordinate q11EdgeS004G001082P00LogDown = q11EdgeS004G001082P00LogY := by
  have hBridge1 : q11EdgeS004G001082P00LogDown = N3.frac (589390535273) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((589390535273 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (39634721385 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082P00LogDown - (1 : Rat)) = N3.frac (39634721385) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((589390535273 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1139146349161 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082P00LogDown + (1 : Rat)) = N3.frac (1139146349161) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39634721385 : Int) * 549755813888 * (1139146349161 : Int) = (39634721385 : Int) * 549755813888 * (1139146349161 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082P00LogDown - (1 : Rat)) / (q11EdgeS004G001082P00LogDown + (1 : Rat))) = N3.frac (39634721385) (1139146349161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082P00LogDown = ((q11EdgeS004G001082P00LogDown - (1 : Rat)) / (q11EdgeS004G001082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082P00LogDown = N3.frac (39634721385) (1139146349161) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082P00LogY = N3.frac (39634721385) (1139146349161) := rfl
  have hInt23 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39634721385 : Int) * 1139146349161 = (39634721385 : Int) * 1139146349161 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082P00LogDown = q11EdgeS004G001082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082P00LogH0 : Rat := ((40491442853820834199490497682090099188797744534601868597530765166424461197267213387836399266763659694632138490004014154436 : Rat) / 40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611)
def q11EdgeS004G001082P00LogH1 : Rat := ((31213643997149022363517618798663870053443183866194283038906961015266309092629892509682840350052651 : Rat) / 93572906816037277214802293230647091289625718892708258745463961757707089290618105993779371689560673)
def q11EdgeS004G001082P00LogH2 : Rat := ((24057225881149502925786482654332374252419321055934115134291304440877825696 : Rat) / 120182110210314778154326945374391514218508389354502988165721144958062942855)
def q11EdgeS004G001082P00LogH3 : Rat := ((18540434269734828192349130824471548161664652252951 : Rat) / 129660835482222737396842732893354344877665167416557)
def q11EdgeS004G001082P00LogH4 : Rat := ((14288336653128583366307156 : Rat) / 128467786075876657614988179)
def q11EdgeS004G001082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P00LogP1 : Rat := ((1570911139266576318225 : Rat) / 1297654404806834925403921)
def q11EdgeS004G001082P00LogP2 : Rat := ((2467761807471812736457585349988396467150625 : Rat) / 1683906954314581005153801725887718764645002174241)
def q11EdgeS004G001082P00LogP3 : Rat := ((3876634512414090913115399362091510862468769179996485769007640625 : Rat) / 2185129276551177784624126279534391167609243442809145239376748090146598961)
def q11EdgeS004G001082P00LogP4 : Rat := ((6089848338416548151394978462571780277688555145720894297439899128662086524706437890625 : Rat) / 2835542630789008400448554340322639129988658148263886628650423083566881493655094121023617323926081)
def q11EdgeS004G001082P00LogP5 : Rat := ((9566610591262606461559947288131407481587020602438604180856071089517592241577266583297103883712447744140625 : Rat) / 3679554384860917572627349613724193817582732252089042405754214726994388109566692047935320189206064059347304802276471563601)
def q11EdgeS004G001082P00LogP6 : Rat := ((15028295142840036393948972495818216246768131908621981303464077189439755248436171136000384329998712068851342659157589629150390625 : Rat) / 4774789955241073603229798928926275314126955714096101626870890098810504918927513240260481351271640578521290413217393370100103215126960235366279521)
theorem q11EdgeS004G001082P00LogH6_exact : hsum (q11EdgeS004G001082P00LogY ^ 2) 6 0 = q11EdgeS004G001082P00LogH6 := by
  have hBridge1 : q11EdgeS004G001082P00LogY = N3.frac (39634721385) (1139146349161) := rfl
  have hInt2 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39634721385 : Int) * (39634721385 : Int) * (1297654404806834925403921 : Int) = (1570911139266576318225 : Int) * 1139146349161 * 1139146349161 := rfl
  have hBridge6 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) = N3.frac (1570911139266576318225) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P00LogY ^ 2) = (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) := pow_two q11EdgeS004G001082P00LogY
  have hBridge8 : (q11EdgeS004G001082P00LogY ^ 2) = N3.frac (1570911139266576318225) (1297654404806834925403921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082P00LogH5_exact : hsum (q11EdgeS004G001082P00LogY ^ 2) 5 1 = q11EdgeS004G001082P00LogH5 := by
  have hBridge1 : q11EdgeS004G001082P00LogY = N3.frac (39634721385) (1139146349161) := rfl
  have hInt2 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39634721385 : Int) * (39634721385 : Int) * (1297654404806834925403921 : Int) = (1570911139266576318225 : Int) * 1139146349161 * 1139146349161 := rfl
  have hBridge6 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) = N3.frac (1570911139266576318225) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P00LogY ^ 2) = (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) := pow_two q11EdgeS004G001082P00LogY
  have hBridge8 : (q11EdgeS004G001082P00LogY ^ 2) = N3.frac (1570911139266576318225) (1297654404806834925403921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1570911139266576318225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1297654404806834925403921 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH6)) = q11EdgeS004G001082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P00LogY ^ 2) 5 0 q11EdgeS004G001082P00LogH6 q11EdgeS004G001082P00LogH5 q11EdgeS004G001082P00LogH6_exact hBridge32
theorem q11EdgeS004G001082P00LogH4_exact : hsum (q11EdgeS004G001082P00LogY ^ 2) 4 2 = q11EdgeS004G001082P00LogH4 := by
  have hBridge1 : q11EdgeS004G001082P00LogY = N3.frac (39634721385) (1139146349161) := rfl
  have hInt2 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39634721385 : Int) * (39634721385 : Int) * (1297654404806834925403921 : Int) = (1570911139266576318225 : Int) * 1139146349161 * 1139146349161 := rfl
  have hBridge6 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) = N3.frac (1570911139266576318225) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P00LogY ^ 2) = (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) := pow_two q11EdgeS004G001082P00LogY
  have hBridge8 : (q11EdgeS004G001082P00LogY ^ 2) = N3.frac (1570911139266576318225) (1297654404806834925403921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P00LogH4 = N3.frac (14288336653128583366307156) (128467786075876657614988179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14274198452875184179443131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1570911139266576318225 : Int) * (1 : Int) * (14274198452875184179443131 : Int) = (1570911139266576318225 : Int) * 1297654404806834925403921 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH5) = N3.frac (1570911139266576318225) (14274198452875184179443131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14274198452875184179443131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128467786075876657614988179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14274198452875184179443131 + (1570911139266576318225 : Int) * 9) * (128467786075876657614988179 : Int) = (14288336653128583366307156 : Int) * 9 * 14274198452875184179443131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH5)) = N3.frac (14288336653128583366307156) (128467786075876657614988179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128467786075876657614988179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128467786075876657614988179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14288336653128583366307156 : Int) * 128467786075876657614988179 = (14288336653128583366307156 : Int) * 128467786075876657614988179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH5)) = q11EdgeS004G001082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P00LogY ^ 2) 4 1 q11EdgeS004G001082P00LogH5 q11EdgeS004G001082P00LogH4 q11EdgeS004G001082P00LogH5_exact hBridge32
theorem q11EdgeS004G001082P00LogH3_exact : hsum (q11EdgeS004G001082P00LogY ^ 2) 3 3 = q11EdgeS004G001082P00LogH3 := by
  have hBridge1 : q11EdgeS004G001082P00LogY = N3.frac (39634721385) (1139146349161) := rfl
  have hInt2 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39634721385 : Int) * (39634721385 : Int) * (1297654404806834925403921 : Int) = (1570911139266576318225 : Int) * 1139146349161 * 1139146349161 := rfl
  have hBridge6 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) = N3.frac (1570911139266576318225) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P00LogY ^ 2) = (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) := pow_two q11EdgeS004G001082P00LogY
  have hBridge8 : (q11EdgeS004G001082P00LogY ^ 2) = N3.frac (1570911139266576318225) (1297654404806834925403921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P00LogH3 = N3.frac (18540434269734828192349130824471548161664652252951) (129660835482222737396842732893354344877665167416557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P00LogH4 = N3.frac (14288336653128583366307156) (128467786075876657614988179) := rfl
  have hInt19 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128467786075876657614988179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18522976497460391056691818984764906411095023916651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1570911139266576318225 : Int) * (14288336653128583366307156 : Int) * (18522976497460391056691818984764906411095023916651 : Int) = (2493967467776733665330262815234535795661190900 : Int) * 1297654404806834925403921 * 128467786075876657614988179 := rfl
  have hBridge23 : ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH4) = N3.frac (2493967467776733665330262815234535795661190900) (18522976497460391056691818984764906411095023916651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18522976497460391056691818984764906411095023916651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129660835482222737396842732893354344877665167416557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18522976497460391056691818984764906411095023916651 + (2493967467776733665330262815234535795661190900 : Int) * 7) * (129660835482222737396842732893354344877665167416557 : Int) = (18540434269734828192349130824471548161664652252951 : Int) * 7 * 18522976497460391056691818984764906411095023916651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH4)) = N3.frac (18540434269734828192349130824471548161664652252951) (129660835482222737396842732893354344877665167416557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129660835482222737396842732893354344877665167416557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129660835482222737396842732893354344877665167416557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18540434269734828192349130824471548161664652252951 : Int) * 129660835482222737396842732893354344877665167416557 = (18540434269734828192349130824471548161664652252951 : Int) * 129660835482222737396842732893354344877665167416557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH4)) = q11EdgeS004G001082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P00LogY ^ 2) 3 2 q11EdgeS004G001082P00LogH4 q11EdgeS004G001082P00LogH3 q11EdgeS004G001082P00LogH4_exact hBridge32
theorem q11EdgeS004G001082P00LogH2_exact : hsum (q11EdgeS004G001082P00LogY ^ 2) 2 4 = q11EdgeS004G001082P00LogH2 := by
  have hBridge1 : q11EdgeS004G001082P00LogY = N3.frac (39634721385) (1139146349161) := rfl
  have hInt2 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39634721385 : Int) * (39634721385 : Int) * (1297654404806834925403921 : Int) = (1570911139266576318225 : Int) * 1139146349161 * 1139146349161 := rfl
  have hBridge6 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) = N3.frac (1570911139266576318225) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P00LogY ^ 2) = (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) := pow_two q11EdgeS004G001082P00LogY
  have hBridge8 : (q11EdgeS004G001082P00LogY ^ 2) = N3.frac (1570911139266576318225) (1297654404806834925403921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P00LogH2 = N3.frac (24057225881149502925786482654332374252419321055934115134291304440877825696) (120182110210314778154326945374391514218508389354502988165721144958062942855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P00LogH3 = N3.frac (18540434269734828192349130824471548161664652252951) (129660835482222737396842732893354344877665167416557) := rfl
  have hInt19 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129660835482222737396842732893354344877665167416557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24036422042062955630865389074878302843701677870900597633144228991612588571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1570911139266576318225 : Int) * (18540434269734828192349130824471548161664652252951 : Int) * (24036422042062955630865389074878302843701677870900597633144228991612588571 : Int) = (4160767817309458984218715890814281743528637006703500229415089853047425 : Int) * 1297654404806834925403921 * 129660835482222737396842732893354344877665167416557 := rfl
  have hBridge23 : ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH3) = N3.frac (4160767817309458984218715890814281743528637006703500229415089853047425) (24036422042062955630865389074878302843701677870900597633144228991612588571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24036422042062955630865389074878302843701677870900597633144228991612588571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (120182110210314778154326945374391514218508389354502988165721144958062942855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24036422042062955630865389074878302843701677870900597633144228991612588571 + (4160767817309458984218715890814281743528637006703500229415089853047425 : Int) * 5) * (120182110210314778154326945374391514218508389354502988165721144958062942855 : Int) = (24057225881149502925786482654332374252419321055934115134291304440877825696 : Int) * 5 * 24036422042062955630865389074878302843701677870900597633144228991612588571 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH3)) = N3.frac (24057225881149502925786482654332374252419321055934115134291304440877825696) (120182110210314778154326945374391514218508389354502988165721144958062942855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120182110210314778154326945374391514218508389354502988165721144958062942855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120182110210314778154326945374391514218508389354502988165721144958062942855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24057225881149502925786482654332374252419321055934115134291304440877825696 : Int) * 120182110210314778154326945374391514218508389354502988165721144958062942855 = (24057225881149502925786482654332374252419321055934115134291304440877825696 : Int) * 120182110210314778154326945374391514218508389354502988165721144958062942855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH3)) = q11EdgeS004G001082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P00LogY ^ 2) 2 3 q11EdgeS004G001082P00LogH3 q11EdgeS004G001082P00LogH2 q11EdgeS004G001082P00LogH3_exact hBridge32
theorem q11EdgeS004G001082P00LogH1_exact : hsum (q11EdgeS004G001082P00LogY ^ 2) 1 5 = q11EdgeS004G001082P00LogH1 := by
  have hBridge1 : q11EdgeS004G001082P00LogY = N3.frac (39634721385) (1139146349161) := rfl
  have hInt2 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39634721385 : Int) * (39634721385 : Int) * (1297654404806834925403921 : Int) = (1570911139266576318225 : Int) * 1139146349161 * 1139146349161 := rfl
  have hBridge6 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) = N3.frac (1570911139266576318225) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P00LogY ^ 2) = (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) := pow_two q11EdgeS004G001082P00LogY
  have hBridge8 : (q11EdgeS004G001082P00LogY ^ 2) = N3.frac (1570911139266576318225) (1297654404806834925403921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P00LogH1 = N3.frac (31213643997149022363517618798663870053443183866194283038906961015266309092629892509682840350052651) (93572906816037277214802293230647091289625718892708258745463961757707089290618105993779371689560673) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P00LogH2 = N3.frac (24057225881149502925786482654332374252419321055934115134291304440877825696) (120182110210314778154326945374391514218508389354502988165721144958062942855) := rfl
  have hInt19 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120182110210314778154326945374391514218508389354502988165721144958062942855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31190968938679092404934097743549030429875239630902752915154653919235696430206035331259790563186891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1570911139266576318225 : Int) * (24057225881149502925786482654332374252419321055934115134291304440877825696 : Int) * (31190968938679092404934097743549030429875239630902752915154653919235696430206035331259790563186891 : Int) = (7558352823309986194507018371613207855981411763843374584102365343537554141285726141016595621920 : Int) * 1297654404806834925403921 * 120182110210314778154326945374391514218508389354502988165721144958062942855 := rfl
  have hBridge23 : ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH2) = N3.frac (7558352823309986194507018371613207855981411763843374584102365343537554141285726141016595621920) (31190968938679092404934097743549030429875239630902752915154653919235696430206035331259790563186891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31190968938679092404934097743549030429875239630902752915154653919235696430206035331259790563186891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93572906816037277214802293230647091289625718892708258745463961757707089290618105993779371689560673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31190968938679092404934097743549030429875239630902752915154653919235696430206035331259790563186891 + (7558352823309986194507018371613207855981411763843374584102365343537554141285726141016595621920 : Int) * 3) * (93572906816037277214802293230647091289625718892708258745463961757707089290618105993779371689560673 : Int) = (31213643997149022363517618798663870053443183866194283038906961015266309092629892509682840350052651 : Int) * 3 * 31190968938679092404934097743549030429875239630902752915154653919235696430206035331259790563186891 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH2)) = N3.frac (31213643997149022363517618798663870053443183866194283038906961015266309092629892509682840350052651) (93572906816037277214802293230647091289625718892708258745463961757707089290618105993779371689560673) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93572906816037277214802293230647091289625718892708258745463961757707089290618105993779371689560673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93572906816037277214802293230647091289625718892708258745463961757707089290618105993779371689560673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31213643997149022363517618798663870053443183866194283038906961015266309092629892509682840350052651 : Int) * 93572906816037277214802293230647091289625718892708258745463961757707089290618105993779371689560673 = (31213643997149022363517618798663870053443183866194283038906961015266309092629892509682840350052651 : Int) * 93572906816037277214802293230647091289625718892708258745463961757707089290618105993779371689560673 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH2)) = q11EdgeS004G001082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P00LogY ^ 2) 1 4 q11EdgeS004G001082P00LogH2 q11EdgeS004G001082P00LogH1 q11EdgeS004G001082P00LogH2_exact hBridge32
theorem q11EdgeS004G001082P00LogH0_exact : hsum (q11EdgeS004G001082P00LogY ^ 2) 0 6 = q11EdgeS004G001082P00LogH0 := by
  have hBridge1 : q11EdgeS004G001082P00LogY = N3.frac (39634721385) (1139146349161) := rfl
  have hInt2 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39634721385 : Int) * (39634721385 : Int) * (1297654404806834925403921 : Int) = (1570911139266576318225 : Int) * 1139146349161 * 1139146349161 := rfl
  have hBridge6 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) = N3.frac (1570911139266576318225) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P00LogY ^ 2) = (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) := pow_two q11EdgeS004G001082P00LogY
  have hBridge8 : (q11EdgeS004G001082P00LogY ^ 2) = N3.frac (1570911139266576318225) (1297654404806834925403921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P00LogH0 = N3.frac (40491442853820834199490497682090099188797744534601868597530765166424461197267213387836399266763659694632138490004014154436) (40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P00LogH1 = N3.frac (31213643997149022363517618798663870053443183866194283038906961015266309092629892509682840350052651) (93572906816037277214802293230647091289625718892708258745463961757707089290618105993779371689560673) := rfl
  have hInt19 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93572906816037277214802293230647091289625718892708258745463961757707089290618105993779371689560673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1570911139266576318225 : Int) * (31213643997149022363517618798663870053443183866194283038906961015266309092629892509682840350052651 : Int) * (40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611 : Int) = (16344620350740900589651931123967195387689761622402134234403169486191992033600860547877185496955041811785664962826954825 : Int) * 1297654404806834925403921 * 93572906816037277214802293230647091289625718892708258745463961757707089290618105993779371689560673 := rfl
  have hBridge23 : ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH1) = N3.frac (16344620350740900589651931123967195387689761622402134234403169486191992033600860547877185496955041811785664962826954825) (40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611 + (16344620350740900589651931123967195387689761622402134234403169486191992033600860547877185496955041811785664962826954825 : Int) * 1) * (40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611 : Int) = (40491442853820834199490497682090099188797744534601868597530765166424461197267213387836399266763659694632138490004014154436 : Int) * 1 * 40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH1)) = N3.frac (40491442853820834199490497682090099188797744534601868597530765166424461197267213387836399266763659694632138490004014154436) (40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40491442853820834199490497682090099188797744534601868597530765166424461197267213387836399266763659694632138490004014154436 : Int) * 40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611 = (40491442853820834199490497682090099188797744534601868597530765166424461197267213387836399266763659694632138490004014154436 : Int) * 40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P00LogY ^ 2) * q11EdgeS004G001082P00LogH1)) = q11EdgeS004G001082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P00LogY ^ 2) 0 5 q11EdgeS004G001082P00LogH1 q11EdgeS004G001082P00LogH0 q11EdgeS004G001082P00LogH1_exact hBridge32
theorem q11EdgeS004G001082P00LogP0_exact : (q11EdgeS004G001082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P00LogP0 := by
  have hBridge1 : q11EdgeS004G001082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082P00LogP1_exact : (q11EdgeS004G001082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P00LogP1 := by
  have hBridge1 : q11EdgeS004G001082P00LogP1 = N3.frac (1570911139266576318225) (1297654404806834925403921) := rfl
  have hBridge2 : q11EdgeS004G001082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P00LogY = N3.frac (39634721385) (1139146349161) := rfl
  have hInt4 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39634721385 : Int) * (39634721385 : Int) * (1297654404806834925403921 : Int) = (1570911139266576318225 : Int) * 1139146349161 * 1139146349161 := rfl
  have hBridge8 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) = N3.frac (1570911139266576318225) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P00LogY ^ 2) = (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) := pow_two q11EdgeS004G001082P00LogY
  have hBridge10 : (q11EdgeS004G001082P00LogY ^ 2) = N3.frac (1570911139266576318225) (1297654404806834925403921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1570911139266576318225 : Int) * (1297654404806834925403921 : Int) = (1570911139266576318225 : Int) * 1 * 1297654404806834925403921 := rfl
  have hBridge15 : (q11EdgeS004G001082P00LogP0 * (q11EdgeS004G001082P00LogY ^ 2)) = N3.frac (1570911139266576318225) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1570911139266576318225 : Int) * 1297654404806834925403921 = (1570911139266576318225 : Int) * 1297654404806834925403921 := rfl
  have hBridge19 : (q11EdgeS004G001082P00LogP0 * (q11EdgeS004G001082P00LogY ^ 2)) = q11EdgeS004G001082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P00LogY ^ 2) 0 q11EdgeS004G001082P00LogP0 q11EdgeS004G001082P00LogP1 q11EdgeS004G001082P00LogP0_exact hBridge19
theorem q11EdgeS004G001082P00LogP2_exact : (q11EdgeS004G001082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P00LogP2 := by
  have hBridge1 : q11EdgeS004G001082P00LogP2 = N3.frac (2467761807471812736457585349988396467150625) (1683906954314581005153801725887718764645002174241) := rfl
  have hBridge2 : q11EdgeS004G001082P00LogP1 = N3.frac (1570911139266576318225) (1297654404806834925403921) := rfl
  have hBridge3 : q11EdgeS004G001082P00LogY = N3.frac (39634721385) (1139146349161) := rfl
  have hInt4 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39634721385 : Int) * (39634721385 : Int) * (1297654404806834925403921 : Int) = (1570911139266576318225 : Int) * 1139146349161 * 1139146349161 := rfl
  have hBridge8 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) = N3.frac (1570911139266576318225) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P00LogY ^ 2) = (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) := pow_two q11EdgeS004G001082P00LogY
  have hBridge10 : (q11EdgeS004G001082P00LogY ^ 2) = N3.frac (1570911139266576318225) (1297654404806834925403921) := hBridge9.trans hBridge8
  have hInt11 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1683906954314581005153801725887718764645002174241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1570911139266576318225 : Int) * (1570911139266576318225 : Int) * (1683906954314581005153801725887718764645002174241 : Int) = (2467761807471812736457585349988396467150625 : Int) * 1297654404806834925403921 * 1297654404806834925403921 := rfl
  have hBridge15 : (q11EdgeS004G001082P00LogP1 * (q11EdgeS004G001082P00LogY ^ 2)) = N3.frac (2467761807471812736457585349988396467150625) (1683906954314581005153801725887718764645002174241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1683906954314581005153801725887718764645002174241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1683906954314581005153801725887718764645002174241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2467761807471812736457585349988396467150625 : Int) * 1683906954314581005153801725887718764645002174241 = (2467761807471812736457585349988396467150625 : Int) * 1683906954314581005153801725887718764645002174241 := rfl
  have hBridge19 : (q11EdgeS004G001082P00LogP1 * (q11EdgeS004G001082P00LogY ^ 2)) = q11EdgeS004G001082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P00LogY ^ 2) 1 q11EdgeS004G001082P00LogP1 q11EdgeS004G001082P00LogP2 q11EdgeS004G001082P00LogP1_exact hBridge19
theorem q11EdgeS004G001082P00LogP3_exact : (q11EdgeS004G001082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P00LogP3 := by
  have hBridge1 : q11EdgeS004G001082P00LogP3 = N3.frac (3876634512414090913115399362091510862468769179996485769007640625) (2185129276551177784624126279534391167609243442809145239376748090146598961) := rfl
  have hBridge2 : q11EdgeS004G001082P00LogP2 = N3.frac (2467761807471812736457585349988396467150625) (1683906954314581005153801725887718764645002174241) := rfl
  have hBridge3 : q11EdgeS004G001082P00LogY = N3.frac (39634721385) (1139146349161) := rfl
  have hInt4 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39634721385 : Int) * (39634721385 : Int) * (1297654404806834925403921 : Int) = (1570911139266576318225 : Int) * 1139146349161 * 1139146349161 := rfl
  have hBridge8 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) = N3.frac (1570911139266576318225) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P00LogY ^ 2) = (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) := pow_two q11EdgeS004G001082P00LogY
  have hBridge10 : (q11EdgeS004G001082P00LogY ^ 2) = N3.frac (1570911139266576318225) (1297654404806834925403921) := hBridge9.trans hBridge8
  have hInt11 : (1683906954314581005153801725887718764645002174241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2185129276551177784624126279534391167609243442809145239376748090146598961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2467761807471812736457585349988396467150625 : Int) * (1570911139266576318225 : Int) * (2185129276551177784624126279534391167609243442809145239376748090146598961 : Int) = (3876634512414090913115399362091510862468769179996485769007640625 : Int) * 1683906954314581005153801725887718764645002174241 * 1297654404806834925403921 := rfl
  have hBridge15 : (q11EdgeS004G001082P00LogP2 * (q11EdgeS004G001082P00LogY ^ 2)) = N3.frac (3876634512414090913115399362091510862468769179996485769007640625) (2185129276551177784624126279534391167609243442809145239376748090146598961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2185129276551177784624126279534391167609243442809145239376748090146598961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2185129276551177784624126279534391167609243442809145239376748090146598961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3876634512414090913115399362091510862468769179996485769007640625 : Int) * 2185129276551177784624126279534391167609243442809145239376748090146598961 = (3876634512414090913115399362091510862468769179996485769007640625 : Int) * 2185129276551177784624126279534391167609243442809145239376748090146598961 := rfl
  have hBridge19 : (q11EdgeS004G001082P00LogP2 * (q11EdgeS004G001082P00LogY ^ 2)) = q11EdgeS004G001082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P00LogY ^ 2) 2 q11EdgeS004G001082P00LogP2 q11EdgeS004G001082P00LogP3 q11EdgeS004G001082P00LogP2_exact hBridge19
theorem q11EdgeS004G001082P00LogP4_exact : (q11EdgeS004G001082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P00LogP4 := by
  have hBridge1 : q11EdgeS004G001082P00LogP4 = N3.frac (6089848338416548151394978462571780277688555145720894297439899128662086524706437890625) (2835542630789008400448554340322639129988658148263886628650423083566881493655094121023617323926081) := rfl
  have hBridge2 : q11EdgeS004G001082P00LogP3 = N3.frac (3876634512414090913115399362091510862468769179996485769007640625) (2185129276551177784624126279534391167609243442809145239376748090146598961) := rfl
  have hBridge3 : q11EdgeS004G001082P00LogY = N3.frac (39634721385) (1139146349161) := rfl
  have hInt4 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39634721385 : Int) * (39634721385 : Int) * (1297654404806834925403921 : Int) = (1570911139266576318225 : Int) * 1139146349161 * 1139146349161 := rfl
  have hBridge8 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) = N3.frac (1570911139266576318225) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P00LogY ^ 2) = (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) := pow_two q11EdgeS004G001082P00LogY
  have hBridge10 : (q11EdgeS004G001082P00LogY ^ 2) = N3.frac (1570911139266576318225) (1297654404806834925403921) := hBridge9.trans hBridge8
  have hInt11 : (2185129276551177784624126279534391167609243442809145239376748090146598961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2835542630789008400448554340322639129988658148263886628650423083566881493655094121023617323926081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3876634512414090913115399362091510862468769179996485769007640625 : Int) * (1570911139266576318225 : Int) * (2835542630789008400448554340322639129988658148263886628650423083566881493655094121023617323926081 : Int) = (6089848338416548151394978462571780277688555145720894297439899128662086524706437890625 : Int) * 2185129276551177784624126279534391167609243442809145239376748090146598961 * 1297654404806834925403921 := rfl
  have hBridge15 : (q11EdgeS004G001082P00LogP3 * (q11EdgeS004G001082P00LogY ^ 2)) = N3.frac (6089848338416548151394978462571780277688555145720894297439899128662086524706437890625) (2835542630789008400448554340322639129988658148263886628650423083566881493655094121023617323926081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2835542630789008400448554340322639129988658148263886628650423083566881493655094121023617323926081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2835542630789008400448554340322639129988658148263886628650423083566881493655094121023617323926081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6089848338416548151394978462571780277688555145720894297439899128662086524706437890625 : Int) * 2835542630789008400448554340322639129988658148263886628650423083566881493655094121023617323926081 = (6089848338416548151394978462571780277688555145720894297439899128662086524706437890625 : Int) * 2835542630789008400448554340322639129988658148263886628650423083566881493655094121023617323926081 := rfl
  have hBridge19 : (q11EdgeS004G001082P00LogP3 * (q11EdgeS004G001082P00LogY ^ 2)) = q11EdgeS004G001082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P00LogY ^ 2) 3 q11EdgeS004G001082P00LogP3 q11EdgeS004G001082P00LogP4 q11EdgeS004G001082P00LogP3_exact hBridge19
theorem q11EdgeS004G001082P00LogP5_exact : (q11EdgeS004G001082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P00LogP5 := by
  have hBridge1 : q11EdgeS004G001082P00LogP5 = N3.frac (9566610591262606461559947288131407481587020602438604180856071089517592241577266583297103883712447744140625) (3679554384860917572627349613724193817582732252089042405754214726994388109566692047935320189206064059347304802276471563601) := rfl
  have hBridge2 : q11EdgeS004G001082P00LogP4 = N3.frac (6089848338416548151394978462571780277688555145720894297439899128662086524706437890625) (2835542630789008400448554340322639129988658148263886628650423083566881493655094121023617323926081) := rfl
  have hBridge3 : q11EdgeS004G001082P00LogY = N3.frac (39634721385) (1139146349161) := rfl
  have hInt4 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39634721385 : Int) * (39634721385 : Int) * (1297654404806834925403921 : Int) = (1570911139266576318225 : Int) * 1139146349161 * 1139146349161 := rfl
  have hBridge8 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) = N3.frac (1570911139266576318225) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P00LogY ^ 2) = (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) := pow_two q11EdgeS004G001082P00LogY
  have hBridge10 : (q11EdgeS004G001082P00LogY ^ 2) = N3.frac (1570911139266576318225) (1297654404806834925403921) := hBridge9.trans hBridge8
  have hInt11 : (2835542630789008400448554340322639129988658148263886628650423083566881493655094121023617323926081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3679554384860917572627349613724193817582732252089042405754214726994388109566692047935320189206064059347304802276471563601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6089848338416548151394978462571780277688555145720894297439899128662086524706437890625 : Int) * (1570911139266576318225 : Int) * (3679554384860917572627349613724193817582732252089042405754214726994388109566692047935320189206064059347304802276471563601 : Int) = (9566610591262606461559947288131407481587020602438604180856071089517592241577266583297103883712447744140625 : Int) * 2835542630789008400448554340322639129988658148263886628650423083566881493655094121023617323926081 * 1297654404806834925403921 := rfl
  have hBridge15 : (q11EdgeS004G001082P00LogP4 * (q11EdgeS004G001082P00LogY ^ 2)) = N3.frac (9566610591262606461559947288131407481587020602438604180856071089517592241577266583297103883712447744140625) (3679554384860917572627349613724193817582732252089042405754214726994388109566692047935320189206064059347304802276471563601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3679554384860917572627349613724193817582732252089042405754214726994388109566692047935320189206064059347304802276471563601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3679554384860917572627349613724193817582732252089042405754214726994388109566692047935320189206064059347304802276471563601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9566610591262606461559947288131407481587020602438604180856071089517592241577266583297103883712447744140625 : Int) * 3679554384860917572627349613724193817582732252089042405754214726994388109566692047935320189206064059347304802276471563601 = (9566610591262606461559947288131407481587020602438604180856071089517592241577266583297103883712447744140625 : Int) * 3679554384860917572627349613724193817582732252089042405754214726994388109566692047935320189206064059347304802276471563601 := rfl
  have hBridge19 : (q11EdgeS004G001082P00LogP4 * (q11EdgeS004G001082P00LogY ^ 2)) = q11EdgeS004G001082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P00LogY ^ 2) 4 q11EdgeS004G001082P00LogP4 q11EdgeS004G001082P00LogP5 q11EdgeS004G001082P00LogP4_exact hBridge19
theorem q11EdgeS004G001082P00LogP6_exact : (q11EdgeS004G001082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P00LogP6 := by
  have hBridge1 : q11EdgeS004G001082P00LogP6 = N3.frac (15028295142840036393948972495818216246768131908621981303464077189439755248436171136000384329998712068851342659157589629150390625) (4774789955241073603229798928926275314126955714096101626870890098810504918927513240260481351271640578521290413217393370100103215126960235366279521) := rfl
  have hBridge2 : q11EdgeS004G001082P00LogP5 = N3.frac (9566610591262606461559947288131407481587020602438604180856071089517592241577266583297103883712447744140625) (3679554384860917572627349613724193817582732252089042405754214726994388109566692047935320189206064059347304802276471563601) := rfl
  have hBridge3 : q11EdgeS004G001082P00LogY = N3.frac (39634721385) (1139146349161) := rfl
  have hInt4 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39634721385 : Int) * (39634721385 : Int) * (1297654404806834925403921 : Int) = (1570911139266576318225 : Int) * 1139146349161 * 1139146349161 := rfl
  have hBridge8 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) = N3.frac (1570911139266576318225) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P00LogY ^ 2) = (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) := pow_two q11EdgeS004G001082P00LogY
  have hBridge10 : (q11EdgeS004G001082P00LogY ^ 2) = N3.frac (1570911139266576318225) (1297654404806834925403921) := hBridge9.trans hBridge8
  have hInt11 : (3679554384860917572627349613724193817582732252089042405754214726994388109566692047935320189206064059347304802276471563601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4774789955241073603229798928926275314126955714096101626870890098810504918927513240260481351271640578521290413217393370100103215126960235366279521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9566610591262606461559947288131407481587020602438604180856071089517592241577266583297103883712447744140625 : Int) * (1570911139266576318225 : Int) * (4774789955241073603229798928926275314126955714096101626870890098810504918927513240260481351271640578521290413217393370100103215126960235366279521 : Int) = (15028295142840036393948972495818216246768131908621981303464077189439755248436171136000384329998712068851342659157589629150390625 : Int) * 3679554384860917572627349613724193817582732252089042405754214726994388109566692047935320189206064059347304802276471563601 * 1297654404806834925403921 := rfl
  have hBridge15 : (q11EdgeS004G001082P00LogP5 * (q11EdgeS004G001082P00LogY ^ 2)) = N3.frac (15028295142840036393948972495818216246768131908621981303464077189439755248436171136000384329998712068851342659157589629150390625) (4774789955241073603229798928926275314126955714096101626870890098810504918927513240260481351271640578521290413217393370100103215126960235366279521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4774789955241073603229798928926275314126955714096101626870890098810504918927513240260481351271640578521290413217393370100103215126960235366279521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4774789955241073603229798928926275314126955714096101626870890098810504918927513240260481351271640578521290413217393370100103215126960235366279521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15028295142840036393948972495818216246768131908621981303464077189439755248436171136000384329998712068851342659157589629150390625 : Int) * 4774789955241073603229798928926275314126955714096101626870890098810504918927513240260481351271640578521290413217393370100103215126960235366279521 = (15028295142840036393948972495818216246768131908621981303464077189439755248436171136000384329998712068851342659157589629150390625 : Int) * 4774789955241073603229798928926275314126955714096101626870890098810504918927513240260481351271640578521290413217393370100103215126960235366279521 := rfl
  have hBridge19 : (q11EdgeS004G001082P00LogP5 * (q11EdgeS004G001082P00LogY ^ 2)) = q11EdgeS004G001082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P00LogY ^ 2) 5 q11EdgeS004G001082P00LogP5 q11EdgeS004G001082P00LogP6 q11EdgeS004G001082P00LogP5_exact hBridge19
def q11EdgeS004G001082P00LogPositive : QI := ⟨((400197264845 : Rat) / 274877906944), ((800394529691 : Rat) / 549755813888)⟩
theorem q11EdgeS004G001082P00LogPositive_exact : logPos q11EdgeS004G001082P00LogArgument q11EdgeS004G001082P00LogK = q11EdgeS004G001082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082P00LogArgument q11EdgeS004G001082P00LogK q11EdgeS004G001082P00LogDown q11EdgeS004G001082P00LogUp q11EdgeS004G001082P00LogY q11EdgeS004G001082P00LogH0 q11EdgeS004G001082P00LogP6 q11EdgeS004G001082P00LogPositive
    q11EdgeS004G001082P00LogDown_exact q11EdgeS004G001082P00LogUp_exact q11EdgeS004G001082P00LogY_exact q11EdgeS004G001082P00LogH0_exact q11EdgeS004G001082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P00LogDown = N3.frac (589390535273) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G001082P00LogUp = N3.frac (1178781070547) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G001082P00LogY = N3.frac (39634721385) (1139146349161) := rfl
  have hBridge7 : q11EdgeS004G001082P00LogH0 = N3.frac (40491442853820834199490497682090099188797744534601868597530765166424461197267213387836399266763659694632138490004014154436) (40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611) := rfl
  have hBridge8 : q11EdgeS004G001082P00LogP6 = N3.frac (15028295142840036393948972495818216246768131908621981303464077189439755248436171136000384329998712068851342659157589629150390625) (4774789955241073603229798928926275314126955714096101626870890098810504918927513240260481351271640578521290413217393370100103215126960235366279521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (589390535273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 589390535272 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1139146349161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1139146349160 rfl
  have hInt15 : (0 : Int) * 1139146349161 ≤ (39634721385 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39634721385 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G001082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46107060384590297197720949171348268648850703205468601892081687374385292825028062744583994415374299955605556922641580977894036009376371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39634721385 : Int) * (40491442853820834199490497682090099188797744534601868597530765166424461197267213387836399266763659694632138490004014154436 : Int) * (46107060384590297197720949171348268648850703205468601892081687374385292825028062744583994415374299955605556922641580977894036009376371 : Int) = (1604867055987838046205085384584629385815013117745351553763512576337096676202429526022237632899795942639698989118043708542667221813860 : Int) * 1139146349161 * 40475098233470093298900845750966131993410054772979466463296361996938269205233612527288522081266704652820352825041187199611 := rfl
  have hBridge21 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogH0) = N3.frac (1604867055987838046205085384584629385815013117745351553763512576337096676202429526022237632899795942639698989118043708542667221813860) (46107060384590297197720949171348268648850703205468601892081687374385292825028062744583994415374299955605556922641580977894036009376371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (46107060384590297197720949171348268648850703205468601892081687374385292825028062744583994415374299955605556922641580977894036009376371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46107060384590297197720949171348268648850703205468601892081687374385292825028062744583994415374299955605556922641580977894036009376371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1604867055987838046205085384584629385815013117745351553763512576337096676202429526022237632899795942639698989118043708542667221813860 : Int) * (46107060384590297197720949171348268648850703205468601892081687374385292825028062744583994415374299955605556922641580977894036009376371 : Int) = (3209734111975676092410170769169258771630026235490703107527025152674193352404859052044475265799591885279397978236087417085334443627720 : Int) * 1 * 46107060384590297197720949171348268648850703205468601892081687374385292825028062744583994415374299955605556922641580977894036009376371 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogH0)) = N3.frac (3209734111975676092410170769169258771630026235490703107527025152674193352404859052044475265799591885279397978236087417085334443627720) (46107060384590297197720949171348268648850703205468601892081687374385292825028062744583994415374299955605556922641580977894036009376371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4774789955241073603229798928926275314126955714096101626870890098810504918927513240260481351271640578521290413217393370100103215126960235366279521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5439184545523483592753312908010474641813680049771701873352407112366449227151308995239216771965613369817509926127222757374338674621154941221118591954589831881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39634721385 : Int) * (15028295142840036393948972495818216246768131908621981303464077189439755248436171136000384329998712068851342659157589629150390625 : Int) * (5439184545523483592753312908010474641813680049771701873352407112366449227151308995239216771965613369817509926127222757374338674621154941221118591954589831881 : Int) = (595642290878013620097427624778783078548335314895160508249477834759578563514359099931554176172418850257759903278876083759541206685791015625 : Int) * 1139146349161 * 4774789955241073603229798928926275314126955714096101626870890098810504918927513240260481351271640578521290413217393370100103215126960235366279521 := rfl
  have hBridge31 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogP6) = N3.frac (595642290878013620097427624778783078548335314895160508249477834759578563514359099931554176172418850257759903278876083759541206685791015625) (5439184545523483592753312908010474641813680049771701873352407112366449227151308995239216771965613369817509926127222757374338674621154941221118591954589831881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1139146349161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (39634721385 : Int) * (39634721385 : Int) * (1297654404806834925403921 : Int) = (1570911139266576318225 : Int) * 1139146349161 * 1139146349161 := rfl
  have hBridge36 : (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) = N3.frac (1570911139266576318225) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G001082P00LogY ^ 2) = (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogY) := pow_two q11EdgeS004G001082P00LogY
  have hBridge38 : (q11EdgeS004G001082P00LogY ^ 2) = N3.frac (1570911139266576318225) (1297654404806834925403921) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1297654404806834925403921 - (1570911139266576318225 : Int) * 1) * (1297654404806834925403921 : Int) = (1296083493667568349085696 : Int) * 1 * 1297654404806834925403921 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G001082P00LogY ^ 2)) = N3.frac (1296083493667568349085696) (1297654404806834925403921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5439184545523483592753312908010474641813680049771701873352407112366449227151308995239216771965613369817509926127222757374338674621154941221118591954589831881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1297654404806834925403921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5432599991454666358915065439063297296326416919287238923510112237441670415807870589758585644797706027049773342756538363630926610282320701504676619812817862656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1296083493667568349085696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (595642290878013620097427624778783078548335314895160508249477834759578563514359099931554176172418850257759903278876083759541206685791015625 : Int) * 1297654404806834925403921 * (5432599991454666358915065439063297296326416919287238923510112237441670415807870589758585644797706027049773342756538363630926610282320701504676619812817862656 : Int) = (595642290878013620097427624778783078548335314895160508249477834759578563514359099931554176172418850257759903278876083759541206685791015625 : Int) * 5439184545523483592753312908010474641813680049771701873352407112366449227151308995239216771965613369817509926127222757374338674621154941221118591954589831881 * (1296083493667568349085696 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogP6) / ((1 : Rat) - (q11EdgeS004G001082P00LogY ^ 2))) = N3.frac (595642290878013620097427624778783078548335314895160508249477834759578563514359099931554176172418850257759903278876083759541206685791015625) (5432599991454666358915065439063297296326416919287238923510112237441670415807870589758585644797706027049773342756538363630926610282320701504676619812817862656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5432599991454666358915065439063297296326416919287238923510112237441670415807870589758585644797706027049773342756538363630926610282320701504676619812817862656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2716299995727333179457532719531648648163208459643619461755056118720835207903935294879292822398853013524886671378269181815463305141160350752338309906408931328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (595642290878013620097427624778783078548335314895160508249477834759578563514359099931554176172418850257759903278876083759541206685791015625 : Int) * (2716299995727333179457532719531648648163208459643619461755056118720835207903935294879292822398853013524886671378269181815463305141160350752338309906408931328 : Int) = (595642290878013620097427624778783078548335314895160508249477834759578563514359099931554176172418850257759903278876083759541206685791015625 : Int) * 1 * 5432599991454666358915065439063297296326416919287238923510112237441670415807870589758585644797706027049773342756538363630926610282320701504676619812817862656 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogP6) / ((1 : Rat) - (q11EdgeS004G001082P00LogY ^ 2)))) = N3.frac (595642290878013620097427624778783078548335314895160508249477834759578563514359099931554176172418850257759903278876083759541206685791015625) (2716299995727333179457532719531648648163208459643619461755056118720835207903935294879292822398853013524886671378269181815463305141160350752338309906408931328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G001082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G001082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G001082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G001082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1178781070547 : Int) * 549755813888 - (589390535273 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G001082P00LogUp - q11EdgeS004G001082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1178781070546 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (589390535273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1178781070546 : Int) = (1 : Int) * 1099511627776 * (589390535273 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G001082P00LogUp - q11EdgeS004G001082P00LogDown) / q11EdgeS004G001082P00LogDown) = N3.frac (1) (1178781070546) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (46107060384590297197720949171348268648850703205468601892081687374385292825028062744583994415374299955605556922641580977894036009376371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2716299995727333179457532719531648648163208459643619461755056118720835207903935294879292822398853013524886671378269181815463305141160350752338309906408931328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (29879299953000664974032859914848135129795293056079814079305617305929187286943288243672221046387383148773753385160960999970096356552763858275721408970498244608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3209734111975676092410170769169258771630026235490703107527025152674193352404859052044475265799591885279397978236087417085334443627720 : Int) * 2716299995727333179457532719531648648163208459643619461755056118720835207903935294879292822398853013524886671378269181815463305141160350752338309906408931328 - (595642290878013620097427624778783078548335314895160508249477834759578563514359099931554176172418850257759903278876083759541206685791015625 : Int) * 46107060384590297197720949171348268648850703205468601892081687374385292825028062744583994415374299955605556922641580977894036009376371) * (29879299953000664974032859914848135129795293056079814079305617305929187286943288243672221046387383148773753385160960999970096356552763858275721408970498244608 : Int) = (2080041700796702144959539555771993322204645067904378388556512515350446288604288722145499253506230259619179304441939195382248185510601970227994442213999374685 : Int) * 46107060384590297197720949171348268648850703205468601892081687374385292825028062744583994415374299955605556922641580977894036009376371 * 2716299995727333179457532719531648648163208459643619461755056118720835207903935294879292822398853013524886671378269181815463305141160350752338309906408931328 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogP6) / ((1 : Rat) - (q11EdgeS004G001082P00LogY ^ 2))))) = N3.frac (2080041700796702144959539555771993322204645067904378388556512515350446288604288722145499253506230259619179304441939195382248185510601970227994442213999374685) (29879299953000664974032859914848135129795293056079814079305617305929187286943288243672221046387383148773753385160960999970096356552763858275721408970498244608) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G001082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (29879299953000664974032859914848135129795293056079814079305617305929187286943288243672221046387383148773753385160960999970096356552763858275721408970498244608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14247560478687603461281232793258731427095076110877902068760689404453843730422634240947828791803065847765804951267700672135399034763700417650089935765504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2080041700796702144959539555771993322204645067904378388556512515350446288604288722145499253506230259619179304441939195382248185510601970227994442213999374685 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 29879299953000664974032859914848135129795293056079814079305617305929187286943288243672221046387383148773753385160960999970096356552763858275721408970498244608) * (14247560478687603461281232793258731427095076110877902068760689404453843730422634240947828791803065847765804951267700672135399034763700417650089935765504000000000000000000000 : Int) = (20743153924871128458692293893518071813510817709795138363294643668292859507382816458873848713996543171986236607023043293278486204247902972031569378194104012710916752282792961 : Int) * 29879299953000664974032859914848135129795293056079814079305617305929187286943288243672221046387383148773753385160960999970096356552763858275721408970498244608 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogP6) / ((1 : Rat) - (q11EdgeS004G001082P00LogY ^ 2))))) + ((q11EdgeS004G001082P00LogK : Rat) * L2.lo)) = N3.frac (20743153924871128458692293893518071813510817709795138363294643668292859507382816458873848713996543171986236607023043293278486204247902972031569378194104012710916752282792961) (14247560478687603461281232793258731427095076110877902068760689404453843730422634240947828791803065847765804951267700672135399034763700417650089935765504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (46107060384590297197720949171348268648850703205468601892081687374385292825028062744583994415374299955605556922641580977894036009376371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2716299995727333179457532719531648648163208459643619461755056118720835207903935294879292822398853013524886671378269181815463305141160350752338309906408931328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (29879299953000664974032859914848135129795293056079814079305617305929187286943288243672221046387383148773753385160960999970096356552763858275721408970498244608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3209734111975676092410170769169258771630026235490703107527025152674193352404859052044475265799591885279397978236087417085334443627720 : Int) * 2716299995727333179457532719531648648163208459643619461755056118720835207903935294879292822398853013524886671378269181815463305141160350752338309906408931328 + (595642290878013620097427624778783078548335314895160508249477834759578563514359099931554176172418850257759903278876083759541206685791015625 : Int) * 46107060384590297197720949171348268648850703205468601892081687374385292825028062744583994415374299955605556922641580977894036009376371) * (29879299953000664974032859914848135129795293056079814079305617305929187286943288243672221046387383148773753385160960999970096356552763858275721408970498244608 : Int) = (2080041700796702158063669955088292964348052813037606116619889443043977470092801086856227650822130458113371180235153901052966057645875812937900989301401718435 : Int) * 46107060384590297197720949171348268648850703205468601892081687374385292825028062744583994415374299955605556922641580977894036009376371 * 2716299995727333179457532719531648648163208459643619461755056118720835207903935294879292822398853013524886671378269181815463305141160350752338309906408931328 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogP6) / ((1 : Rat) - (q11EdgeS004G001082P00LogY ^ 2))))) = N3.frac (2080041700796702158063669955088292964348052813037606116619889443043977470092801086856227650822130458113371180235153901052966057645875812937900989301401718435) (29879299953000664974032859914848135129795293056079814079305617305929187286943288243672221046387383148773753385160960999970096356552763858275721408970498244608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (29879299953000664974032859914848135129795293056079814079305617305929187286943288243672221046387383148773753385160960999970096356552763858275721408970498244608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1178781070546 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (378218986746843860430795695124659938351839152608605241510197687416825155530927699286990139827688394288275359305834949366710080462693213395895207708487319552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2080041700796702158063669955088292964348052813037606116619889443043977470092801086856227650822130458113371180235153901052966057645875812937900989301401718435 : Int) * 1178781070546 + (1 : Int) * 29879299953000664974032859914848135129795293056079814079305617305929187286943288243672221046387383148773753385160960999970096356552763858275721408970498244608) * (378218986746843860430795695124659938351839152608605241510197687416825155530927699286990139827688394288275359305834949366710080462693213395895207708487319552 : Int) = (26329641782557592184447893116679162663524750122012084924511556516070737909846666421227191901679989405407257281612735142618587248750493767600719946073703277 : Int) * 29879299953000664974032859914848135129795293056079814079305617305929187286943288243672221046387383148773753385160960999970096356552763858275721408970498244608 * 1178781070546 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogP6) / ((1 : Rat) - (q11EdgeS004G001082P00LogY ^ 2))))) + ((q11EdgeS004G001082P00LogUp - q11EdgeS004G001082P00LogDown) / q11EdgeS004G001082P00LogDown)) = N3.frac (26329641782557592184447893116679162663524750122012084924511556516070737909846666421227191901679989405407257281612735142618587248750493767600719946073703277) (378218986746843860430795695124659938351839152608605241510197687416825155530927699286990139827688394288275359305834949366710080462693213395895207708487319552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G001082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (378218986746843860430795695124659938351839152608605241510197687416825155530927699286990139827688394288275359305834949366710080462693213395895207708487319552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (180348866818830423560521934091882676292342735580732937579249232967770173802818154948706693567127415794503860142629122432093658667894941995570758680576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((26329641782557592184447893116679162663524750122012084924511556516070737909846666421227191901679989405407257281612735142618587248750493767600719946073703277 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 378218986746843860430795695124659938351839152608605241510197687416825155530927699286990139827688394288275359305834949366710080462693213395895207708487319552) * (180348866818830423560521934091882676292342735580732937579249232967770173802818154948706693567127415794503860142629122432093658667894941995570758680576000000000000000000000 : Int) = (262571568669407786762111181692116611806710848586749828915653829899190398928842046364069086748169367742614616537636327959421203795094472987828993561041206229362463237070161 : Int) * 378218986746843860430795695124659938351839152608605241510197687416825155530927699286990139827688394288275359305834949366710080462693213395895207708487319552 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogP6) / ((1 : Rat) - (q11EdgeS004G001082P00LogY ^ 2))))) + ((q11EdgeS004G001082P00LogUp - q11EdgeS004G001082P00LogDown) / q11EdgeS004G001082P00LogDown)) + ((q11EdgeS004G001082P00LogK : Rat) * L2.hi)) = N3.frac (262571568669407786762111181692116611806710848586749828915653829899190398928842046364069086748169367742614616537636327959421203795094472987828993561041206229362463237070161) (180348866818830423560521934091882676292342735580732937579249232967770173802818154948706693567127415794503860142629122432093658667894941995570758680576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (14247560478687603461281232793258731427095076110877902068760689404453843730422634240947828791803065847765804951267700672135399034763700417650089935765504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1600789059380 : Int) * 14247560478687603461281232793258731427095076110877902068760689404453843730422634240947828791803065847765804951267700672135399034763700417650089935765504000000000000000000000 ≤ (20743153924871128458692293893518071813510817709795138363294643668292859507382816458873848713996543171986236607023043293278486204247902972031569378194104012710916752282792961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5186380991945142401985268794571556119915522638058035950572868191399057839174428080591824822420152387816267410928929253427490474738430431609693890005952827681052424704884736 rfl
  have hInt114 : (20743153924871128458692293893518071813510817709795138363294643668292859507382816458873848713996543171986236607023043293278486204247902972031569378194104012710916752282792961 : Int) * 1099511627776 < ((1600789059380 : Int)+1) * 14247560478687603461281232793258731427095076110877902068760689404453843730422634240947828791803065847765804951267700672135399034763700417650089935765504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9061179486742461059295963998687175307179553472819866118187821213054785891248206160356003969382913459949537540338771418707908560025269986040396045759551172318947575295115263 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogP6) / ((1 : Rat) - (q11EdgeS004G001082P00LogY ^ 2))))) + ((q11EdgeS004G001082P00LogK : Rat) * L2.lo))) = N3.frac (1600789059380) 1099511627776 := root129_rdn_cert (1600789059380 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (180348866818830423560521934091882676292342735580732937579249232967770173802818154948706693567127415794503860142629122432093658667894941995570758680576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1600789059382 : Int)-1) * 180348866818830423560521934091882676292342735580732937579249232967770173802818154948706693567127415794503860142629122432093658667894941995570758680576000000000000000000000 < (262571568669407786762111181692116611806710848586749828915653829899190398928842046364069086748169367742614616537636327959421203795094472987828993561041206229362463237070161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53522566744642064226280104978309147025693602288688733144901900001763165218365591620952602961826564253718723765893354079331098131449090120443803373377160503970906228391935 rfl
  have hInt118 : (262571568669407786762111181692116611806710848586749828915653829899190398928842046364069086748169367742614616537636327959421203795094472987828993561041206229362463237070161 : Int) * 1099511627776 ≤ (1600789059382 : Int) * 180348866818830423560521934091882676292342735580732937579249232967770173802818154948706693567127415794503860142629122432093658667894941995570758680576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126826300074188359334241829113573529266649133292044204434347332966007008584452563327754090605300851540785136376735768352762560536445851875126955307198839496029093771608064 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogP6) / ((1 : Rat) - (q11EdgeS004G001082P00LogY ^ 2))))) + ((q11EdgeS004G001082P00LogUp - q11EdgeS004G001082P00LogDown) / q11EdgeS004G001082P00LogDown)) + ((q11EdgeS004G001082P00LogK : Rat) * L2.hi))) = N3.frac (1600789059382) 1099511627776 := root129_rup_cert (1600789059382 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G001082P00LogPositive.lo = N3.frac (400197264845) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G001082P00LogPositive.hi = N3.frac (800394529691) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1600789059380 : Int) * 274877906944 = (400197264845 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogP6) / ((1 : Rat) - (q11EdgeS004G001082P00LogY ^ 2))))) + ((q11EdgeS004G001082P00LogK : Rat) * L2.lo))) = q11EdgeS004G001082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1600789059382 : Int) * 549755813888 = (800394529691 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P00LogY * q11EdgeS004G001082P00LogP6) / ((1 : Rat) - (q11EdgeS004G001082P00LogY ^ 2))))) + ((q11EdgeS004G001082P00LogUp - q11EdgeS004G001082P00LogDown) / q11EdgeS004G001082P00LogDown)) + ((q11EdgeS004G001082P00LogK : Rat) * L2.hi))) = q11EdgeS004G001082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G001082P00LogValue : QI := ⟨((400197264845 : Rat) / 274877906944), ((800394529691 : Rat) / 549755813888)⟩
theorem q11EdgeS004G001082P00LogValue_exact : logI q11EdgeS004G001082P00LogArgument = q11EdgeS004G001082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082P00LogArgument q11EdgeS004G001082P00LogK q11EdgeS004G001082P00LogPositive q11EdgeS004G001082P00LogValue q11EdgeS004G001082P00LogK_exact q11EdgeS004G001082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P00LogArgument = N3.frac (122228848057361192299863673862498234541567441) (28502332419199200701929519139095086025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt7 : (0 : Int) * 28502332419199200701929519139095086025000000 < (122228848057361192299863673862498234541567441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122228848057361192299863673862498234541567440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P00LogPositive.lo = N3.frac (400197264845) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G001082P00LogPositive.hi = N3.frac (800394529691) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G001082P00LogValue.lo = N3.frac (400197264845) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G001082P00LogValue.hi = N3.frac (800394529691) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (400197264845 : Int) * 274877906944 = (400197264845 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G001082P00LogPositive.lo = q11EdgeS004G001082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800394529691 : Int) * 549755813888 = (800394529691 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G001082P00LogPositive.hi = q11EdgeS004G001082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082P00AtanMagnitude : Rat := ((3548809739812594370493 : Rat) / 993444788650000000000)
def q11EdgeS004G001082P00AtanReduced : Rat := ((993444788650000000000 : Rat) / 3548809739812594370493)
def q11EdgeS004G001082P00AtanRatio : Rat := ((24998200869847389971 : Rat) / 893451985170610440116)
def q11EdgeS004G001082P00AtanDown : Rat := ((30763614593 : Rat) / 1099511627776)
def q11EdgeS004G001082P00AtanUp : Rat := ((15381807297 : Rat) / 549755813888)
def q11EdgeS004G001082P00AtanIndex : Nat := 1
theorem q11EdgeS004G001082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082P00AtanArgument = q11EdgeS004G001082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082P00AtanArgument = N3.frac (3548809739812594370493) (993444788650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt5 : (0 : Int) * 993444788650000000000 ≤ (3548809739812594370493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3548809739812594370493 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082P00AtanMagnitude = N3.frac (3548809739812594370493) (993444788650000000000) := rfl
  have hInt8 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3548809739812594370493 : Int) * 993444788650000000000 = (3548809739812594370493 : Int) * 993444788650000000000 := rfl
  have hBridge11 : q11EdgeS004G001082P00AtanArgument = q11EdgeS004G001082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082P00AtanMagnitude = q11EdgeS004G001082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G001082P00AtanMagnitude = N3.frac (3548809739812594370493) (993444788650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt5 : (1 : Int) * 993444788650000000000 < (3548809739812594370493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2555364951162594370492 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G001082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3548809739812594370493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3548809739812594370493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 993444788650000000000 * (3548809739812594370493 : Int) = (993444788650000000000 : Int) * 1 * (3548809739812594370493 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G001082P00AtanMagnitude) = N3.frac (993444788650000000000) (3548809739812594370493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G001082P00AtanReduced = N3.frac (993444788650000000000) (3548809739812594370493) := rfl
  have hInt14 : (3548809739812594370493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3548809739812594370493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (993444788650000000000 : Int) * 3548809739812594370493 = (993444788650000000000 : Int) * 3548809739812594370493 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G001082P00AtanMagnitude) = q11EdgeS004G001082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G001082P00AtanIndex_exact : atIdx q11EdgeS004G001082P00AtanReduced = q11EdgeS004G001082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G001082P00AtanReduced = N3.frac (993444788650000000000) (3548809739812594370493) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3548809739812594370493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3548809739812594370492 rfl
  have hInt12 : (1 : Int) * 3548809739812594370493 ≤ (993444788650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4398748569387405629507 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3548809739812594370493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3548809739812594370492 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (993444788650000000000 : Int) * 8 < (3 : Int) * 3548809739812594370493 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2698870910237783111478 rfl
  have hBridge25 : q11EdgeS004G001082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G001082P00AtanIndex]
theorem q11EdgeS004G001082P00AtanRatio_exact : (q11EdgeS004G001082P00AtanReduced - (q11EdgeS004G001082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082P00AtanReduced * ((q11EdgeS004G001082P00AtanIndex : Rat) / 4)) = q11EdgeS004G001082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G001082P00AtanReduced = N3.frac (993444788650000000000) (3548809739812594370493) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G001082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G001082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G001082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3548809739812594370493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14195238959250377481972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((993444788650000000000 : Int) * 4 - (1 : Int) * 3548809739812594370493) * (14195238959250377481972 : Int) = (424969414787405629507 : Int) * 3548809739812594370493 * 4 := rfl
  have hBridge16 : (q11EdgeS004G001082P00AtanReduced - ((q11EdgeS004G001082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (424969414787405629507) (14195238959250377481972) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3548809739812594370493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3548809739812594370493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (993444788650000000000 : Int) * (1 : Int) * (3548809739812594370493 : Int) = (248361197162500000000 : Int) * 3548809739812594370493 * 4 := rfl
  have hBridge22 : (q11EdgeS004G001082P00AtanReduced * ((q11EdgeS004G001082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (248361197162500000000) (3548809739812594370493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3548809739812594370493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3548809739812594370493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3548809739812594370493 + (248361197162500000000 : Int) * 1) * (3548809739812594370493 : Int) = (3797170936975094370493 : Int) * 1 * 3548809739812594370493 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082P00AtanReduced * ((q11EdgeS004G001082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3797170936975094370493) (3548809739812594370493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14195238959250377481972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3548809739812594370493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (893451985170610440116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3797170936975094370493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (424969414787405629507 : Int) * 3548809739812594370493 * (893451985170610440116 : Int) = (24998200869847389971 : Int) * 14195238959250377481972 * (3797170936975094370493 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082P00AtanReduced - ((q11EdgeS004G001082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P00AtanReduced * ((q11EdgeS004G001082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24998200869847389971) (893451985170610440116) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082P00AtanRatio = N3.frac (24998200869847389971) (893451985170610440116) := rfl
  have hInt35 : (893451985170610440116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (893451985170610440116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24998200869847389971 : Int) * 893451985170610440116 = (24998200869847389971 : Int) * 893451985170610440116 := rfl
  have hBridge38 : ((q11EdgeS004G001082P00AtanReduced - ((q11EdgeS004G001082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P00AtanReduced * ((q11EdgeS004G001082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082P00AtanDown_exact : rdn q11EdgeS004G001082P00AtanRatio = q11EdgeS004G001082P00AtanDown := by
  have hBridge1 : q11EdgeS004G001082P00AtanRatio = N3.frac (24998200869847389971) (893451985170610440116) := rfl
  have hInt2 : 0 < (893451985170610440116 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30763614593 : Int) * 893451985170610440116 ≤ (24998200869847389971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 737911933448537221708 rfl
  have hInt4 : (24998200869847389971 : Int) * 1099511627776 < ((30763614593 : Int)+1) * 893451985170610440116 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155540051722073218407 rfl
  have hBridge5 : (rdn q11EdgeS004G001082P00AtanRatio) = N3.frac (30763614593) 1099511627776 := root129_rdn_cert (30763614593 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P00AtanDown = N3.frac (30763614593) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30763614593 : Int) * 1099511627776 = (30763614593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082P00AtanRatio) = q11EdgeS004G001082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082P00AtanUp_exact : rup q11EdgeS004G001082P00AtanRatio = q11EdgeS004G001082P00AtanUp := by
  have hBridge1 : q11EdgeS004G001082P00AtanRatio = N3.frac (24998200869847389971) (893451985170610440116) := rfl
  have hInt2 : 0 < (893451985170610440116 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30763614594 : Int)-1) * 893451985170610440116 < (24998200869847389971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737911933448537221707 rfl
  have hInt4 : (24998200869847389971 : Int) * 1099511627776 ≤ (30763614594 : Int) * 893451985170610440116 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155540051722073218408 rfl
  have hBridge5 : (rup q11EdgeS004G001082P00AtanRatio) = N3.frac (30763614594) 1099511627776 := root129_rup_cert (30763614594 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P00AtanUp = N3.frac (15381807297) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30763614594 : Int) * 549755813888 = (15381807297 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082P00AtanRatio) = q11EdgeS004G001082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082P00AtanH0 : Rat := ((8945162093343911361512614713579512848932350776922694650944151850460553385991781810900717296845467364304726116189731896084933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G001082P00AtanH1 : Rat := ((2465906878248945361156042084052260367267249857673672531362774030147191684487972216908213811465930043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G001082P00AtanH2 : Rat := ((1223740765766612003319765634221952429036402452746731865499524595767613238213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G001082P00AtanH3 : Rat := ((144600620715284829364453619394964935698398808767039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G001082P00AtanH4 : Rat := ((13289666415915481138767095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G001082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P00AtanP1 : Rat := ((946399982826642555649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G001082P00AtanP2 : Rat := ((895672927494269324256633111445910061811201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G001082P00AtanP3 : Rat := ((847664843198865151389114012058420738857541240922596752374024449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G001082P00AtanP4 : Rat := ((802229993046154634010803521088859659569012453633503961772705397777091096444569062401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G001082P00AtanP5 : Rat := ((759230451641898322466993805234768279965542330085752556577324907518097444158732132244085383991642396053249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G001082P00AtanP6 : Rat := ((718535686395356643700396470318217879543080427194430115401611108775794411660652740056213423634019231062650507771873584449753601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G001082P00AtanH6_exact : hsum (-q11EdgeS004G001082P00AtanDown ^ 2) 6 0 = q11EdgeS004G001082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G001082P00AtanDown = N3.frac (30763614593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30763614593 : Int) * (30763614593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (946399982826642555649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P00AtanDown ^ 2) = (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) := pow_two q11EdgeS004G001082P00AtanDown
  have hBridge8 : (q11EdgeS004G001082P00AtanDown ^ 2) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P00AtanDown ^ 2)) = N3.frac (-946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082P00AtanH5_exact : hsum (-q11EdgeS004G001082P00AtanDown ^ 2) 5 1 = q11EdgeS004G001082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G001082P00AtanDown = N3.frac (30763614593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30763614593 : Int) * (30763614593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (946399982826642555649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P00AtanDown ^ 2) = (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) := pow_two q11EdgeS004G001082P00AtanDown
  have hBridge8 : (q11EdgeS004G001082P00AtanDown ^ 2) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P00AtanDown ^ 2)) = N3.frac (-946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-946399982826642555649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH6)) = q11EdgeS004G001082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P00AtanDown ^ 2) 5 0 q11EdgeS004G001082P00AtanH6 q11EdgeS004G001082P00AtanH5 q11EdgeS004G001082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dd4583f2fe69feee : q11EdgeS004G001082P00AtanH4 = N3.frac (13289666415915481138767095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P00AtanH4_exact : hsum (-q11EdgeS004G001082P00AtanDown ^ 2) 4 2 = q11EdgeS004G001082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G001082P00AtanDown = N3.frac (30763614593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30763614593 : Int) * (30763614593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (946399982826642555649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P00AtanDown ^ 2) = (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) := pow_two q11EdgeS004G001082P00AtanDown
  have hBridge8 : (q11EdgeS004G001082P00AtanDown ^ 2) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P00AtanDown ^ 2)) = N3.frac (-946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P00AtanH4 = N3.frac (13289666415915481138767095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd4583f2fe69feee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-946399982826642555649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-946399982826642555649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH5) = N3.frac (-946399982826642555649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-946399982826642555649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289666415915481138767095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH5)) = N3.frac (13289666415915481138767095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289666415915481138767095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289666415915481138767095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH5)) = q11EdgeS004G001082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P00AtanDown ^ 2) 4 1 q11EdgeS004G001082P00AtanH5 q11EdgeS004G001082P00AtanH4 q11EdgeS004G001082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0dd2b63912d7bdac : q11EdgeS004G001082P00AtanH3 = N3.frac (144600620715284829364453619394964935698398808767039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P00AtanH3_exact : hsum (-q11EdgeS004G001082P00AtanDown ^ 2) 3 3 = q11EdgeS004G001082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G001082P00AtanDown = N3.frac (30763614593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30763614593 : Int) * (30763614593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (946399982826642555649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P00AtanDown ^ 2) = (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) := pow_two q11EdgeS004G001082P00AtanDown
  have hBridge8 : (q11EdgeS004G001082P00AtanDown ^ 2) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P00AtanDown ^ 2)) = N3.frac (-946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P00AtanH3 = N3.frac (144600620715284829364453619394964935698398808767039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0dd2b63912d7bdac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P00AtanH4 = N3.frac (13289666415915481138767095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd4583f2fe69feee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-946399982826642555649 : Int) * (13289666415915481138767095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-12577340067794219673025577706726178219787569655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH4) = N3.frac (-12577340067794219673025577706726178219787569655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-12577340067794219673025577706726178219787569655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144600620715284829364453619394964935698398808767039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH4)) = N3.frac (144600620715284829364453619394964935698398808767039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144600620715284829364453619394964935698398808767039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144600620715284829364453619394964935698398808767039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH4)) = q11EdgeS004G001082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P00AtanDown ^ 2) 3 2 q11EdgeS004G001082P00AtanH4 q11EdgeS004G001082P00AtanH3 q11EdgeS004G001082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_466d564641fe72bc : q11EdgeS004G001082P00AtanH2 = N3.frac (1223740765766612003319765634221952429036402452746731865499524595767613238213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P00AtanH2_exact : hsum (-q11EdgeS004G001082P00AtanDown ^ 2) 2 4 = q11EdgeS004G001082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G001082P00AtanDown = N3.frac (30763614593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30763614593 : Int) * (30763614593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (946399982826642555649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P00AtanDown ^ 2) = (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) := pow_two q11EdgeS004G001082P00AtanDown
  have hBridge8 : (q11EdgeS004G001082P00AtanDown ^ 2) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P00AtanDown ^ 2)) = N3.frac (-946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P00AtanH2 = N3.frac (1223740765766612003319765634221952429036402452746731865499524595767613238213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_466d564641fe72bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P00AtanH3 = N3.frac (144600620715284829364453619394964935698398808767039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0dd2b63912d7bdac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-946399982826642555649 : Int) * (144600620715284829364453619394964935698398808767039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-136850024961667416291906758578020486408777557614414495749700345634453311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH3) = N3.frac (-136850024961667416291906758578020486408777557614414495749700345634453311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-136850024961667416291906758578020486408777557614414495749700345634453311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223740765766612003319765634221952429036402452746731865499524595767613238213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH3)) = N3.frac (1223740765766612003319765634221952429036402452746731865499524595767613238213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223740765766612003319765634221952429036402452746731865499524595767613238213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223740765766612003319765634221952429036402452746731865499524595767613238213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH3)) = q11EdgeS004G001082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P00AtanDown ^ 2) 2 3 q11EdgeS004G001082P00AtanH3 q11EdgeS004G001082P00AtanH2 q11EdgeS004G001082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e0242bce0bbf2c0b : q11EdgeS004G001082P00AtanH1 = N3.frac (2465906878248945361156042084052260367267249857673672531362774030147191684487972216908213811465930043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P00AtanH1_exact : hsum (-q11EdgeS004G001082P00AtanDown ^ 2) 1 5 = q11EdgeS004G001082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G001082P00AtanDown = N3.frac (30763614593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30763614593 : Int) * (30763614593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (946399982826642555649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P00AtanDown ^ 2) = (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) := pow_two q11EdgeS004G001082P00AtanDown
  have hBridge8 : (q11EdgeS004G001082P00AtanDown ^ 2) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P00AtanDown ^ 2)) = N3.frac (-946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P00AtanH1 = N3.frac (2465906878248945361156042084052260367267249857673672531362774030147191684487972216908213811465930043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0242bce0bbf2c0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P00AtanH2 = N3.frac (1223740765766612003319765634221952429036402452746731865499524595767613238213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_466d564641fe72bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-946399982826642555649 : Int) * (1223740765766612003319765634221952429036402452746731865499524595767613238213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1158148239705784010207986573572325098873865648261417926059026887472098788667618368307398945815237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH2) = N3.frac (-1158148239705784010207986573572325098873865648261417926059026887472098788667618368307398945815237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1158148239705784010207986573572325098873865648261417926059026887472098788667618368307398945815237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465906878248945361156042084052260367267249857673672531362774030147191684487972216908213811465930043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH2)) = N3.frac (2465906878248945361156042084052260367267249857673672531362774030147191684487972216908213811465930043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465906878248945361156042084052260367267249857673672531362774030147191684487972216908213811465930043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465906878248945361156042084052260367267249857673672531362774030147191684487972216908213811465930043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH2)) = q11EdgeS004G001082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P00AtanDown ^ 2) 1 4 q11EdgeS004G001082P00AtanH2 q11EdgeS004G001082P00AtanH1 q11EdgeS004G001082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_32ba8a7bff4a1e42 : q11EdgeS004G001082P00AtanH0 = N3.frac (8945162093343911361512614713579512848932350776922694650944151850460553385991781810900717296845467364304726116189731896084933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P00AtanH0_exact : hsum (-q11EdgeS004G001082P00AtanDown ^ 2) 0 6 = q11EdgeS004G001082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G001082P00AtanDown = N3.frac (30763614593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30763614593 : Int) * (30763614593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (946399982826642555649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P00AtanDown ^ 2) = (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) := pow_two q11EdgeS004G001082P00AtanDown
  have hBridge8 : (q11EdgeS004G001082P00AtanDown ^ 2) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P00AtanDown ^ 2)) = N3.frac (-946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P00AtanH0 = N3.frac (8945162093343911361512614713579512848932350776922694650944151850460553385991781810900717296845467364304726116189731896084933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_32ba8a7bff4a1e42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P00AtanH1 = N3.frac (2465906878248945361156042084052260367267249857673672531362774030147191684487972216908213811465930043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0242bce0bbf2c0b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-946399982826642555649 : Int) * (2465906878248945361156042084052260367267249857673672531362774030147191684487972216908213811465930043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2333734227226901645145217410923295620079795230564821014082819952790624296572928491003852270210221620678374695838168462907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH1) = N3.frac (-2333734227226901645145217410923295620079795230564821014082819952790624296572928491003852270210221620678374695838168462907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2333734227226901645145217410923295620079795230564821014082819952790624296572928491003852270210221620678374695838168462907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945162093343911361512614713579512848932350776922694650944151850460553385991781810900717296845467364304726116189731896084933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH1)) = N3.frac (8945162093343911361512614713579512848932350776922694650944151850460553385991781810900717296845467364304726116189731896084933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945162093343911361512614713579512848932350776922694650944151850460553385991781810900717296845467364304726116189731896084933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945162093343911361512614713579512848932350776922694650944151850460553385991781810900717296845467364304726116189731896084933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P00AtanDown ^ 2)) * q11EdgeS004G001082P00AtanH1)) = q11EdgeS004G001082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P00AtanDown ^ 2) 0 5 q11EdgeS004G001082P00AtanH1 q11EdgeS004G001082P00AtanH0 q11EdgeS004G001082P00AtanH1_exact hBridge33
theorem q11EdgeS004G001082P00AtanP0_exact : (q11EdgeS004G001082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G001082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b1adf1ebbd30cf91 : q11EdgeS004G001082P00AtanP1 = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P00AtanP1_exact : (q11EdgeS004G001082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G001082P00AtanP1 = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1adf1ebbd30cf91
  have hBridge2 : q11EdgeS004G001082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P00AtanDown = N3.frac (30763614593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30763614593 : Int) * (30763614593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (946399982826642555649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P00AtanDown ^ 2) = (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) := pow_two q11EdgeS004G001082P00AtanDown
  have hBridge10 : (q11EdgeS004G001082P00AtanDown ^ 2) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (946399982826642555649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (946399982826642555649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P00AtanP0 * (q11EdgeS004G001082P00AtanDown ^ 2)) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (946399982826642555649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (946399982826642555649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P00AtanP0 * (q11EdgeS004G001082P00AtanDown ^ 2)) = q11EdgeS004G001082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P00AtanDown ^ 2) 0 q11EdgeS004G001082P00AtanP0 q11EdgeS004G001082P00AtanP1 q11EdgeS004G001082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_117bea2855276932 : q11EdgeS004G001082P00AtanP2 = N3.frac (895672927494269324256633111445910061811201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P00AtanP2_exact : (q11EdgeS004G001082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G001082P00AtanP2 = N3.frac (895672927494269324256633111445910061811201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_117bea2855276932
  have hBridge2 : q11EdgeS004G001082P00AtanP1 = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1adf1ebbd30cf91
  have hBridge3 : q11EdgeS004G001082P00AtanDown = N3.frac (30763614593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30763614593 : Int) * (30763614593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (946399982826642555649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P00AtanDown ^ 2) = (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) := pow_two q11EdgeS004G001082P00AtanDown
  have hBridge10 : (q11EdgeS004G001082P00AtanDown ^ 2) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (946399982826642555649 : Int) * (946399982826642555649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (895672927494269324256633111445910061811201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P00AtanP1 * (q11EdgeS004G001082P00AtanDown ^ 2)) = N3.frac (895672927494269324256633111445910061811201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (895672927494269324256633111445910061811201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (895672927494269324256633111445910061811201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P00AtanP1 * (q11EdgeS004G001082P00AtanDown ^ 2)) = q11EdgeS004G001082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P00AtanDown ^ 2) 1 q11EdgeS004G001082P00AtanP1 q11EdgeS004G001082P00AtanP2 q11EdgeS004G001082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_71f045edee553a78 : q11EdgeS004G001082P00AtanP3 = N3.frac (847664843198865151389114012058420738857541240922596752374024449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P00AtanP3_exact : (q11EdgeS004G001082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G001082P00AtanP3 = N3.frac (847664843198865151389114012058420738857541240922596752374024449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_71f045edee553a78
  have hBridge2 : q11EdgeS004G001082P00AtanP2 = N3.frac (895672927494269324256633111445910061811201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_117bea2855276932
  have hBridge3 : q11EdgeS004G001082P00AtanDown = N3.frac (30763614593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30763614593 : Int) * (30763614593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (946399982826642555649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P00AtanDown ^ 2) = (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) := pow_two q11EdgeS004G001082P00AtanDown
  have hBridge10 : (q11EdgeS004G001082P00AtanDown ^ 2) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (895672927494269324256633111445910061811201 : Int) * (946399982826642555649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (847664843198865151389114012058420738857541240922596752374024449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P00AtanP2 * (q11EdgeS004G001082P00AtanDown ^ 2)) = N3.frac (847664843198865151389114012058420738857541240922596752374024449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (847664843198865151389114012058420738857541240922596752374024449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (847664843198865151389114012058420738857541240922596752374024449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P00AtanP2 * (q11EdgeS004G001082P00AtanDown ^ 2)) = q11EdgeS004G001082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P00AtanDown ^ 2) 2 q11EdgeS004G001082P00AtanP2 q11EdgeS004G001082P00AtanP3 q11EdgeS004G001082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1cdfb318646f4421 : q11EdgeS004G001082P00AtanP4 = N3.frac (802229993046154634010803521088859659569012453633503961772705397777091096444569062401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P00AtanP4_exact : (q11EdgeS004G001082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G001082P00AtanP4 = N3.frac (802229993046154634010803521088859659569012453633503961772705397777091096444569062401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1cdfb318646f4421
  have hBridge2 : q11EdgeS004G001082P00AtanP3 = N3.frac (847664843198865151389114012058420738857541240922596752374024449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_71f045edee553a78
  have hBridge3 : q11EdgeS004G001082P00AtanDown = N3.frac (30763614593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30763614593 : Int) * (30763614593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (946399982826642555649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P00AtanDown ^ 2) = (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) := pow_two q11EdgeS004G001082P00AtanDown
  have hBridge10 : (q11EdgeS004G001082P00AtanDown ^ 2) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (847664843198865151389114012058420738857541240922596752374024449 : Int) * (946399982826642555649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (802229993046154634010803521088859659569012453633503961772705397777091096444569062401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P00AtanP3 * (q11EdgeS004G001082P00AtanDown ^ 2)) = N3.frac (802229993046154634010803521088859659569012453633503961772705397777091096444569062401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (802229993046154634010803521088859659569012453633503961772705397777091096444569062401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (802229993046154634010803521088859659569012453633503961772705397777091096444569062401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P00AtanP3 * (q11EdgeS004G001082P00AtanDown ^ 2)) = q11EdgeS004G001082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P00AtanDown ^ 2) 3 q11EdgeS004G001082P00AtanP3 q11EdgeS004G001082P00AtanP4 q11EdgeS004G001082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_970596acf1e4302d : q11EdgeS004G001082P00AtanP5 = N3.frac (759230451641898322466993805234768279965542330085752556577324907518097444158732132244085383991642396053249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P00AtanP5_exact : (q11EdgeS004G001082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G001082P00AtanP5 = N3.frac (759230451641898322466993805234768279965542330085752556577324907518097444158732132244085383991642396053249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_970596acf1e4302d
  have hBridge2 : q11EdgeS004G001082P00AtanP4 = N3.frac (802229993046154634010803521088859659569012453633503961772705397777091096444569062401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1cdfb318646f4421
  have hBridge3 : q11EdgeS004G001082P00AtanDown = N3.frac (30763614593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30763614593 : Int) * (30763614593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (946399982826642555649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P00AtanDown ^ 2) = (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) := pow_two q11EdgeS004G001082P00AtanDown
  have hBridge10 : (q11EdgeS004G001082P00AtanDown ^ 2) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (802229993046154634010803521088859659569012453633503961772705397777091096444569062401 : Int) * (946399982826642555649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (759230451641898322466993805234768279965542330085752556577324907518097444158732132244085383991642396053249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P00AtanP4 * (q11EdgeS004G001082P00AtanDown ^ 2)) = N3.frac (759230451641898322466993805234768279965542330085752556577324907518097444158732132244085383991642396053249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (759230451641898322466993805234768279965542330085752556577324907518097444158732132244085383991642396053249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (759230451641898322466993805234768279965542330085752556577324907518097444158732132244085383991642396053249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P00AtanP4 * (q11EdgeS004G001082P00AtanDown ^ 2)) = q11EdgeS004G001082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P00AtanDown ^ 2) 4 q11EdgeS004G001082P00AtanP4 q11EdgeS004G001082P00AtanP5 q11EdgeS004G001082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7f0730b90f1b753e : q11EdgeS004G001082P00AtanP6 = N3.frac (718535686395356643700396470318217879543080427194430115401611108775794411660652740056213423634019231062650507771873584449753601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P00AtanP6_exact : (q11EdgeS004G001082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G001082P00AtanP6 = N3.frac (718535686395356643700396470318217879543080427194430115401611108775794411660652740056213423634019231062650507771873584449753601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f0730b90f1b753e
  have hBridge2 : q11EdgeS004G001082P00AtanP5 = N3.frac (759230451641898322466993805234768279965542330085752556577324907518097444158732132244085383991642396053249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_970596acf1e4302d
  have hBridge3 : q11EdgeS004G001082P00AtanDown = N3.frac (30763614593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30763614593 : Int) * (30763614593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (946399982826642555649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P00AtanDown ^ 2) = (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanDown) := pow_two q11EdgeS004G001082P00AtanDown
  have hBridge10 : (q11EdgeS004G001082P00AtanDown ^ 2) = N3.frac (946399982826642555649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (759230451641898322466993805234768279965542330085752556577324907518097444158732132244085383991642396053249 : Int) * (946399982826642555649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (718535686395356643700396470318217879543080427194430115401611108775794411660652740056213423634019231062650507771873584449753601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P00AtanP5 * (q11EdgeS004G001082P00AtanDown ^ 2)) = N3.frac (718535686395356643700396470318217879543080427194430115401611108775794411660652740056213423634019231062650507771873584449753601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (718535686395356643700396470318217879543080427194430115401611108775794411660652740056213423634019231062650507771873584449753601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (718535686395356643700396470318217879543080427194430115401611108775794411660652740056213423634019231062650507771873584449753601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P00AtanP5 * (q11EdgeS004G001082P00AtanDown ^ 2)) = q11EdgeS004G001082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P00AtanDown ^ 2) 5 q11EdgeS004G001082P00AtanP5 q11EdgeS004G001082P00AtanP6 q11EdgeS004G001082P00AtanP5_exact hBridge19
def q11EdgeS004G001082P00AtanSeries : QI := ⟨((4324825430094025444325172909554196195333583645518468874920933639101950879794143403824440570682209517541413191102338165259098482937358961519885612680132379476727 : Rat) / (45045 * 2 ^ 520)), ((4324825430234644607927342731264933656465873279093893305323431889243725528361627879301783272581708042519346613976268504769636091088661629498839681733751063248137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G001082P00AtanShifted : QI := ⟨((4024654939974628561405635668797465048104445228363414566980765247512868635889623137697475638385974313280023704535543153972469512254704753290178003861964260762825655146040003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4024654939988039049907317438388922489028484053882027026914465805530287482089961318429855122047210689264768169589819196904931243259222491940427125432843807881198324089862223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G001082P00AtanPositive : QI := ⟨((19136718038472457880065651189476475967900948760049899530973316521142329672094740334178750825652676662221908656408033897505297972200509603466676646545771136262286595642283789127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19136718038485868368641057899034274264092359650515311592812816399641753445016215944749075482743437320869011572116720116817190548548290313816230863777205387145702856348737729721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G001082P00AtanValue : QI := ⟨((356749086713 : Rat) / 274877906944), ((713498173427 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5bde622757cc7223 : q11EdgeS004G001082P00AtanSeries.lo = N3.frac (4324825430094025444325172909554196195333583645518468874920933639101950879794143403824440570682209517541413191102338165259098482937358961519885612680132379476727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b44e1f6285e85938 : q11EdgeS004G001082P00AtanSeries.hi = N3.frac (4324825430234644607927342731264933656465873279093893305323431889243725528361627879301783272581708042519346613976268504769636091088661629498839681733751063248137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P00AtanSeries_exact : atser q11EdgeS004G001082P00AtanRatio = q11EdgeS004G001082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082P00AtanRatio q11EdgeS004G001082P00AtanDown q11EdgeS004G001082P00AtanUp q11EdgeS004G001082P00AtanH0 q11EdgeS004G001082P00AtanP6 q11EdgeS004G001082P00AtanSeries
    q11EdgeS004G001082P00AtanDown_exact q11EdgeS004G001082P00AtanUp_exact q11EdgeS004G001082P00AtanH0_exact q11EdgeS004G001082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P00AtanDown = N3.frac (30763614593) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082P00AtanUp = N3.frac (15381807297) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G001082P00AtanH0 = N3.frac (8945162093343911361512614713579512848932350776922694650944151850460553385991781810900717296845467364304726116189731896084933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_32ba8a7bff4a1e42
  have hBridge7 : q11EdgeS004G001082P00AtanP6 = N3.frac (718535686395356643700396470318217879543080427194430115401611108775794411660652740056213423634019231062650507771873584449753601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f0730b90f1b753e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (30763614593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30763614593 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G001082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (30763614593 : Int) * (8945162093343911361512614713579512848932350776922694650944151850460553385991781810900717296845467364304726116189731896084933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (275185519111545179728727972556261216745246270830733896796668551094836233916152340695897273107402732674430119646882649715156004406227269 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanH0) = N3.frac (275185519111545179728727972556261216745246270830733896796668551094836233916152340695897273107402732674430119646882649715156004406227269) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30763614593 : Int) * (718535686395356643700396470318217879543080427194430115401611108775794411660652740056213423634019231062650507771873584449753601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22104754927583465211581018374167218912865025202211244346487677561645939327731505997898762919630005107961594058149670117529657754977899393 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanP6) = N3.frac (22104754927583465211581018374167218912865025202211244346487677561645939327731505997898762919630005107961594058149670117529657754977899393) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (22104754927583465211581018374167218912865025202211244346487677561645939327731505997898762919630005107961594058149670117529657754977899393 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (22104754927583465211581018374167218912865025202211244346487677561645939327731505997898762919630005107961594058149670117529657754977899393 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanP6) / (13 : Rat)) = N3.frac (22104754927583465211581018374167218912865025202211244346487677561645939327731505997898762919630005107961594058149670117529657754977899393) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((275185519111545179728727972556261216745246270830733896796668551094836233916152340695897273107402732674430119646882649715156004406227269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (22104754927583465211581018374167218912865025202211244346487677561645939327731505997898762919630005107961594058149670117529657754977899393 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4324825430094025444325172909554196195333583645518468874920933639101950879794143403824440570682209517541413191102338165259098482937358961519885612680132379476727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanH0) - ((q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanP6) / (13 : Rat))) = N3.frac (4324825430094025444325172909554196195333583645518468874920933639101950879794143403824440570682209517541413191102338165259098482937358961519885612680132379476727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((275185519111545179728727972556261216745246270830733896796668551094836233916152340695897273107402732674430119646882649715156004406227269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (22104754927583465211581018374167218912865025202211244346487677561645939327731505997898762919630005107961594058149670117529657754977899393 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4324825430094025444478358861202349609249840102851447701987088263753274803115303009326646930223388854106851618135374100657272329760336175434366140922129222270217 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanH0) + ((q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanP6) / (13 : Rat))) = N3.frac (4324825430094025444478358861202349609249840102851447701987088263753274803115303009326646930223388854106851618135374100657272329760336175434366140922129222270217) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15381807297 : Int) * 1099511627776 - (30763614593 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G001082P00AtanUp - q11EdgeS004G001082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4324825430094025444478358861202349609249840102851447701987088263753274803115303009326646930223388854106851618135374100657272329760336175434366140922129222270217 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4324825430234644607927342731264933656465873279093893305323431889243725528361627879301783272581708042519346613976268504769636091088661629498839681733751063248137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanH0) + ((q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P00AtanUp - q11EdgeS004G001082P00AtanDown)) = N3.frac (4324825430234644607927342731264933656465873279093893305323431889243725528361627879301783272581708042519346613976268504769636091088661629498839681733751063248137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G001082P00AtanSeries.lo = N3.frac (4324825430094025444325172909554196195333583645518468874920933639101950879794143403824440570682209517541413191102338165259098482937358961519885612680132379476727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bde622757cc7223
  have hBridge52 : q11EdgeS004G001082P00AtanSeries.hi = N3.frac (4324825430234644607927342731264933656465873279093893305323431889243725528361627879301783272581708042519346613976268504769636091088661629498839681733751063248137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b44e1f6285e85938
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4324825430094025444325172909554196195333583645518468874920933639101950879794143403824440570682209517541413191102338165259098482937358961519885612680132379476727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4324825430094025444325172909554196195333583645518468874920933639101950879794143403824440570682209517541413191102338165259098482937358961519885612680132379476727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanH0) - ((q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanP6) / (13 : Rat))) = q11EdgeS004G001082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4324825430234644607927342731264933656465873279093893305323431889243725528361627879301783272581708042519346613976268504769636091088661629498839681733751063248137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4324825430234644607927342731264933656465873279093893305323431889243725528361627879301783272581708042519346613976268504769636091088661629498839681733751063248137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanH0) + ((q11EdgeS004G001082P00AtanDown * q11EdgeS004G001082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P00AtanUp - q11EdgeS004G001082P00AtanDown)) = q11EdgeS004G001082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_92032bcb6ad99318 : q11EdgeS004G001082P00AtanShifted.lo = N3.frac (4024654939974628561405635668797465048104445228363414566980765247512868635889623137697475638385974313280023704535543153972469512254704753290178003861964260762825655146040003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40c77f5b94ec3412 : q11EdgeS004G001082P00AtanShifted.hi = N3.frac (4024654939988039049907317438388922489028484053882027026914465805530287482089961318429855122047210689264768169589819196904931243259222491940427125432843807881198324089862223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P00AtanShifted_exact : atanS q11EdgeS004G001082P00AtanReduced = q11EdgeS004G001082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082P00AtanReduced q11EdgeS004G001082P00AtanRatio q11EdgeS004G001082P00AtanIndex q11EdgeS004G001082P00AtanSeries q11EdgeS004G001082P00AtanShifted
    q11EdgeS004G001082P00AtanIndex_exact q11EdgeS004G001082P00AtanRatio_exact q11EdgeS004G001082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G001082P00AtanSeries.lo = N3.frac (4324825430094025444325172909554196195333583645518468874920933639101950879794143403824440570682209517541413191102338165259098482937358961519885612680132379476727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bde622757cc7223
  have hBridge9 : q11EdgeS004G001082P00AtanSeries.hi = N3.frac (4324825430234644607927342731264933656465873279093893305323431889243725528361627879301783272581708042519346613976268504769636091088661629498839681733751063248137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b44e1f6285e85938
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4324825430094025444325172909554196195333583645518468874920933639101950879794143403824440570682209517541413191102338165259098482937358961519885612680132379476727 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4024654939974628561405635668797465048104445228363414566980765247512868635889623137697475638385974313280023704535543153972469512254704753290178003861964260762825655146040003399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G001082P00AtanSeries.lo) = N3.frac (4024654939974628561405635668797465048104445228363414566980765247512868635889623137697475638385974313280023704535543153972469512254704753290178003861964260762825655146040003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4324825430234644607927342731264933656465873279093893305323431889243725528361627879301783272581708042519346613976268504769636091088661629498839681733751063248137 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4024654939988039049907317438388922489028484053882027026914465805530287482089961318429855122047210689264768169589819196904931243259222491940427125432843807881198324089862223033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G001082P00AtanSeries.hi) = N3.frac (4024654939988039049907317438388922489028484053882027026914465805530287482089961318429855122047210689264768169589819196904931243259222491940427125432843807881198324089862223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G001082P00AtanShifted.lo = N3.frac (4024654939974628561405635668797465048104445228363414566980765247512868635889623137697475638385974313280023704535543153972469512254704753290178003861964260762825655146040003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92032bcb6ad99318
  have hBridge21 : q11EdgeS004G001082P00AtanShifted.hi = N3.frac (4024654939988039049907317438388922489028484053882027026914465805530287482089961318429855122047210689264768169589819196904931243259222491940427125432843807881198324089862223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40c77f5b94ec3412
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4024654939974628561405635668797465048104445228363414566980765247512868635889623137697475638385974313280023704535543153972469512254704753290178003861964260762825655146040003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4024654939974628561405635668797465048104445228363414566980765247512868635889623137697475638385974313280023704535543153972469512254704753290178003861964260762825655146040003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G001082P00AtanSeries.lo) = q11EdgeS004G001082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4024654939988039049907317438388922489028484053882027026914465805530287482089961318429855122047210689264768169589819196904931243259222491940427125432843807881198324089862223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4024654939988039049907317438388922489028484053882027026914465805530287482089961318429855122047210689264768169589819196904931243259222491940427125432843807881198324089862223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G001082P00AtanSeries.hi) = q11EdgeS004G001082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G001082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d088875cce2c40c1 : q11EdgeS004G001082P00AtanPositive.lo = N3.frac (19136718038472457880065651189476475967900948760049899530973316521142329672094740334178750825652676662221908656408033897505297972200509603466676646545771136262286595642283789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ab296142aaca1ad : q11EdgeS004G001082P00AtanPositive.hi = N3.frac (19136718038485868368641057899034274264092359650515311592812816399641753445016215944749075482743437320869011572116720116817190548548290313816230863777205387145702856348737729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P00AtanPositive_exact : atanP q11EdgeS004G001082P00AtanMagnitude = q11EdgeS004G001082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082P00AtanMagnitude q11EdgeS004G001082P00AtanReduced q11EdgeS004G001082P00AtanShifted q11EdgeS004G001082P00AtanPositive
    q11EdgeS004G001082P00AtanReduced_exact q11EdgeS004G001082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P00AtanMagnitude = N3.frac (3548809739812594370493) (993444788650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt7 : (1 : Int) * 993444788650000000000 < (3548809739812594370493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2555364951162594370492 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G001082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G001082P00AtanShifted.lo = N3.frac (4024654939974628561405635668797465048104445228363414566980765247512868635889623137697475638385974313280023704535543153972469512254704753290178003861964260762825655146040003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92032bcb6ad99318
  have hBridge24 : q11EdgeS004G001082P00AtanShifted.hi = N3.frac (4024654939988039049907317438388922489028484053882027026914465805530287482089961318429855122047210689264768169589819196904931243259222491940427125432843807881198324089862223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40c77f5b94ec3412
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4024654939988039049907317438388922489028484053882027026914465805530287482089961318429855122047210689264768169589819196904931243259222491940427125432843807881198324089862223033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19136718038472457880065651189476475967900948760049899530973316521142329672094740334178750825652676662221908656408033897505297972200509603466676646545771136262286595642283789127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P00AtanShifted.hi) = N3.frac (19136718038472457880065651189476475967900948760049899530973316521142329672094740334178750825652676662221908656408033897505297972200509603466676646545771136262286595642283789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4024654939974628561405635668797465048104445228363414566980765247512868635889623137697475638385974313280023704535543153972469512254704753290178003861964260762825655146040003399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19136718038485868368641057899034274264092359650515311592812816399641753445016215944749075482743437320869011572116720116817190548548290313816230863777205387145702856348737729721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P00AtanShifted.lo) = N3.frac (19136718038485868368641057899034274264092359650515311592812816399641753445016215944749075482743437320869011572116720116817190548548290313816230863777205387145702856348737729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G001082P00AtanPositive.lo = N3.frac (19136718038472457880065651189476475967900948760049899530973316521142329672094740334178750825652676662221908656408033897505297972200509603466676646545771136262286595642283789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d088875cce2c40c1
  have hBridge46 : q11EdgeS004G001082P00AtanPositive.hi = N3.frac (19136718038485868368641057899034274264092359650515311592812816399641753445016215944749075482743437320869011572116720116817190548548290313816230863777205387145702856348737729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ab296142aaca1ad
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19136718038472457880065651189476475967900948760049899530973316521142329672094740334178750825652676662221908656408033897505297972200509603466676646545771136262286595642283789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19136718038472457880065651189476475967900948760049899530973316521142329672094740334178750825652676662221908656408033897505297972200509603466676646545771136262286595642283789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P00AtanShifted.hi) = q11EdgeS004G001082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19136718038485868368641057899034274264092359650515311592812816399641753445016215944749075482743437320869011572116720116817190548548290313816230863777205387145702856348737729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19136718038485868368641057899034274264092359650515311592812816399641753445016215944749075482743437320869011572116720116817190548548290313816230863777205387145702856348737729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P00AtanShifted.lo) = q11EdgeS004G001082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G001082P00AtanValue_exact : atanI q11EdgeS004G001082P00AtanArgument = q11EdgeS004G001082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082P00AtanArgument q11EdgeS004G001082P00AtanMagnitude q11EdgeS004G001082P00AtanPositive q11EdgeS004G001082P00AtanValue
    q11EdgeS004G001082P00AtanMagnitude_exact q11EdgeS004G001082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P00AtanArgument = N3.frac (3548809739812594370493) (993444788650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt7 : (0 : Int) * 993444788650000000000 ≤ (3548809739812594370493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3548809739812594370493 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P00AtanPositive.lo = N3.frac (19136718038472457880065651189476475967900948760049899530973316521142329672094740334178750825652676662221908656408033897505297972200509603466676646545771136262286595642283789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d088875cce2c40c1
  have hBridge10 : q11EdgeS004G001082P00AtanPositive.hi = N3.frac (19136718038485868368641057899034274264092359650515311592812816399641753445016215944749075482743437320869011572116720116817190548548290313816230863777205387145702856348737729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ab296142aaca1ad
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1426996346852 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19136718038472457880065651189476475967900948760049899530973316521142329672094740334178750825652676662221908656408033897505297972200509603466676646545771136262286595642283789127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 911494579142643214967563026211824928231825139915995984831445902366740638650597584872407246858083776291130995868892078102289039914815454924762646136151670472957197164899991552 rfl
  have hInt13 : (19136718038472457880065651189476475967900948760049899530973316521142329672094740334178750825652676662221908656408033897505297972200509603466676646545771136262286595642283789127 : Int) * 1099511627776 < ((1426996346852 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13833493414125527838506849963148095452928038956484989359396040065222294047254258947599282884023951499595038072783702261758730092196125298083955706390192521527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G001082P00AtanPositive.lo) = N3.frac (1426996346852) 1099511627776 := root129_rdn_cert (1426996346852 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1426996346854 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19136718038485868368641057899034274264092359650515311592812816399641753445016215944749075482743437320869011572116720116817190548548290313816230863777205387145702856348737729721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 911494708691354708620011836949473992750815383247894903259616777700745558806876491051989475074065297858267545254630993639995829335802046015825597553986291613317128443444330495 rfl
  have hInt17 : (19136718038485868368641057899034274264092359650515311592812816399641753445016215944749075482743437320869011572116720116817190548548290313816230863777205387145702856348737729721 : Int) * 1099511627776 ≤ (1426996346854 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13833493284576816344854401152410446388409048713153090440967869189888289127097980041419700655807969978027901523397963346221023302775138706992892754972357900386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G001082P00AtanPositive.hi) = N3.frac (1426996346854) 1099511627776 := root129_rup_cert (1426996346854 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082P00AtanValue.lo = N3.frac (356749086713) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G001082P00AtanValue.hi = N3.frac (713498173427) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1426996346852 : Int) * 274877906944 = (356749086713 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082P00AtanPositive.lo) = q11EdgeS004G001082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1426996346854 : Int) * 549755813888 = (713498173427 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082P00AtanPositive.hi) = q11EdgeS004G001082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082P00 : EV := ⟨⟨((200120950423 : Rat) / 1099511627776), ((200120950427 : Rat) / 1099511627776)⟩, ⟨((400197264845 : Rat) / 549755813888), ((800394529691 : Rat) / 1099511627776)⟩, ⟨((356749086713 : Rat) / 274877906944), ((713498173427 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G001082P00AtU_exact : edge q11EdgeS004G001082P00U q11EdgeS004G001082Y = q11EdgeS004G001082P00 := by
  refine q11Edge082_exact q11EdgeS004G001082P00U q11EdgeS004G001082Y q11EdgeS004G001082P00LogArgument q11EdgeS004G001082P00AtanArgument q11EdgeS004G001082P00LogValue q11EdgeS004G001082P00AtanValue q11EdgeS004G001082P00
    q11EdgeS004G001082P00LogArgument_exact q11EdgeS004G001082P00AtanArgument_exact q11EdgeS004G001082P00LogValue_exact q11EdgeS004G001082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P00U = N3.frac (10646429219437783111479) (5338757572619232605000) := rfl
  have hBridge5 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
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
  have hInt17 : 0 < (5338757572619232605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5338757572619232604999 rfl
  have hInt18 : (0 : Int) * 5338757572619232605000 ≤ (10646429219437783111479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10646429219437783111479 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082P00LogValue.lo = N3.frac (400197264845) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G001082P00LogValue.hi = N3.frac (800394529691) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (400197264845 : Int) * (549755813888 : Int) = (400197264845 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P00LogValue.lo) = N3.frac (400197264845) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (800394529691 : Int) * (1099511627776 : Int) = (800394529691 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P00LogValue.hi) = N3.frac (800394529691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082P00AtanValue.lo = N3.frac (356749086713) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G001082P00AtanValue.hi = N3.frac (713498173427) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((400197264845 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-149558549043 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P00LogValue.lo) - (1 : Rat)) = N3.frac (-149558549043) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2935013014486009484683761418240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10646429219437783111479 : Int) * (-149558549043 : Int) * (2935013014486009484683761418240000 : Int) = (-1592264506548113894365329157764597 : Int) * 5338757572619232605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1592264506548113894365329157764597) (2935013014486009484683761418240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2292978917567194909909188608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (356749086713 : Int) * (2292978917567194909909188608 : Int) = (1661299317425047538472421875 : Int) * 1067751514523846521 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082P00AtanValue.lo) = N3.frac (1661299317425047538472421875) (2292978917567194909909188608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2935013014486009484683761418240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2292978917567194909909188608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2935013014486009484683761418240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1592264506548113894365329157764597 : Int) * 2292978917567194909909188608 + (1661299317425047538472421875 : Int) * 2935013014486009484683761418240000) * (2935013014486009484683761418240000 : Int) = (534198619755946954879370842235403 : Int) * 2935013014486009484683761418240000 * 2292978917567194909909188608 := rfl
  have hBridge57 : ((q11EdgeS004G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P00AtanValue.lo)) = N3.frac (534198619755946954879370842235403) (2935013014486009484683761418240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((800394529691 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-299117098085 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P00LogValue.hi) - (1 : Rat)) = N3.frac (-299117098085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1174005205794403793873504567296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10646429219437783111479 : Int) * (-299117098085 : Int) * (1174005205794403793873504567296000 : Int) = (-636905802617116271902244106483543 : Int) * 5338757572619232605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P00LogValue.hi) - (1 : Rat))) = N3.frac (-636905802617116271902244106483543) (1174005205794403793873504567296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4585957835134389819818377216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (713498173427 : Int) * (4585957835134389819818377216 : Int) = (3322598634854751849391640625 : Int) * 1067751514523846521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082P00AtanValue.hi) = N3.frac (3322598634854751849391640625) (4585957835134389819818377216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1174005205794403793873504567296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4585957835134389819818377216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1174005205794403793873504567296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-636905802617116271902244106483543 : Int) * 4585957835134389819818377216 + (3322598634854751849391640625 : Int) * 1174005205794403793873504567296000) * (1174005205794403793873504567296000 : Int) = (213679447905700201542015893516457 : Int) * 1174005205794403793873504567296000 * 4585957835134389819818377216 := rfl
  have hBridge77 : ((q11EdgeS004G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P00AtanValue.hi)) = N3.frac (213679447905700201542015893516457) (1174005205794403793873504567296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2935013014486009484683761418240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (200120950423 : Int) * 2935013014486009484683761418240000 ≤ (534198619755946954879370842235403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 739223304220663856232835189833728 rfl
  have hInt80 : (534198619755946954879370842235403 : Int) * 1099511627776 < ((200120950423 : Int)+1) * 2935013014486009484683761418240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2195789710265345628450926228406271 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P00AtanValue.lo))) = N3.frac (200120950423) 1099511627776 := root129_rdn_cert (200120950423 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1174005205794403793873504567296000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((200120950427 : Int)-1) * 1174005205794403793873504567296000 < (213679447905700201542015893516457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425613164527230310015323846213631 rfl
  have hInt84 : (213679447905700201542015893516457 : Int) * 1099511627776 ≤ (200120950427 : Int) * 1174005205794403793873504567296000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748392041267173483858180721082368 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P00AtanValue.hi))) = N3.frac (200120950427) 1099511627776 := root129_rup_cert (200120950427 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082P00.g.lo = N3.frac (200120950423) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200120950423 : Int) * 1099511627776 = (200120950423 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P00AtanValue.lo))) = q11EdgeS004G001082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082P00.g.hi = N3.frac (200120950427) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (200120950427 : Int) * 1099511627776 = (200120950427 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P00AtanValue.hi))) = q11EdgeS004G001082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082P00.l.lo = N3.frac (400197264845) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (400197264845 : Int) * 549755813888 = (400197264845 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P00LogValue.lo) = q11EdgeS004G001082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082P00.l.hi = N3.frac (800394529691) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (800394529691 : Int) * 1099511627776 = (800394529691 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P00LogValue.hi) = q11EdgeS004G001082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082P00.a.lo = N3.frac (356749086713) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (356749086713 : Int) * 274877906944 = (356749086713 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G001082P00AtanValue.lo = q11EdgeS004G001082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082P00.a.hi = N3.frac (713498173427) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (713498173427 : Int) * 549755813888 = (713498173427 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G001082P00AtanValue.hi = q11EdgeS004G001082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082P00_exact : edge (q11EdgeS004G001082X - pinnedEdge 0) q11EdgeS004G001082Y = q11EdgeS004G001082P00 := by
  rw [q11EdgeS004G001082P00U_exact]
  exact q11EdgeS004G001082P00AtU_exact

end Li2Lean.P0.Q11Data
end
