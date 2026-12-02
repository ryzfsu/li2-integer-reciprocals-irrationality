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
def q11EdgeS004G001082P08U : Rat := ((5307671646818550506479 : Rat) / 5338757572619232605000)
def q11EdgeS004G001082P08LogArgument : Rat := ((37053771243304132464187580120525027420977441 : Rat) / 28502332419199200701929519139095086025000000)
def q11EdgeS004G001082P08AtanArgument : Rat := ((5307671646818550506479 : Rat) / 2980334365950000000000)
theorem q11EdgeS004G001082P08U_exact : q11EdgeS004G001082X - pinnedEdge 8 = q11EdgeS004G001082P08U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11981118612592591262729 : Int) * 32 - (40 : Int) * 5338757572619232605000) * (5338757572619232605000 : Int) = (5307671646818550506479 : Int) * 5338757572619232605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G001082X - pinnedEdge 8) = N3.frac (5307671646818550506479) (5338757572619232605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082P08U = N3.frac (5307671646818550506479) (5338757572619232605000) := rfl
  have hInt9 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5307671646818550506479 : Int) * 5338757572619232605000 = (5307671646818550506479 : Int) * 5338757572619232605000 := rfl
  have hBridge12 : (q11EdgeS004G001082X - pinnedEdge 8) = q11EdgeS004G001082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G001082P08LogArgument_exact : q11EdgeS004G001082P08U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082P08LogArgument := by
  have hBridge1 : q11EdgeS004G001082P08U = N3.frac (5307671646818550506479) (5338757572619232605000) := rfl
  have hInt2 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5307671646818550506479 : Int) * (5307671646818550506479 : Int) * (28502332419199200701929519139095086025000000 : Int) = (28171378310441543944785080120525027420977441 : Int) * 5338757572619232605000 * 5338757572619232605000 := rfl
  have hBridge6 : (q11EdgeS004G001082P08U * q11EdgeS004G001082P08U) = N3.frac (28171378310441543944785080120525027420977441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P08U ^ 2) = (q11EdgeS004G001082P08U * q11EdgeS004G001082P08U) := pow_two q11EdgeS004G001082P08U
  have hBridge8 : (q11EdgeS004G001082P08U ^ 2) = N3.frac (28171378310441543944785080120525027420977441) (28502332419199200701929519139095086025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((28171378310441543944785080120525027420977441 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 28502332419199200701929519139095086025000000) * (28502332419199200701929519139095086025000000 : Int) = (37053771243304132464187580120525027420977441 : Int) * 28502332419199200701929519139095086025000000 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082P08U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (37053771243304132464187580120525027420977441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082P08LogArgument = N3.frac (37053771243304132464187580120525027420977441) (28502332419199200701929519139095086025000000) := rfl
  have hInt23 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37053771243304132464187580120525027420977441 : Int) * 28502332419199200701929519139095086025000000 = (37053771243304132464187580120525027420977441 : Int) * 28502332419199200701929519139095086025000000 := rfl
  have hBridge26 : ((q11EdgeS004G001082P08U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082P08AtanArgument_exact : q11EdgeS004G001082P08U / q11EdgeS004G001082Y = q11EdgeS004G001082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G001082P08U = N3.frac (5307671646818550506479) (5338757572619232605000) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5307671646818550506479 : Int) * 1067751514523846521 * (2980334365950000000000 : Int) = (5307671646818550506479 : Int) * 5338757572619232605000 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082P08U / q11EdgeS004G001082Y) = N3.frac (5307671646818550506479) (2980334365950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082P08AtanArgument = N3.frac (5307671646818550506479) (2980334365950000000000) := rfl
  have hInt10 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5307671646818550506479 : Int) * 2980334365950000000000 = (5307671646818550506479 : Int) * 2980334365950000000000 := rfl
  have hBridge13 : (q11EdgeS004G001082P08U / q11EdgeS004G001082Y) = q11EdgeS004G001082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082P08LogK : Int := 0
def q11EdgeS004G001082P08LogDown : Rat := ((1429393627713 : Rat) / 1099511627776)
def q11EdgeS004G001082P08LogUp : Rat := ((714696813857 : Rat) / 549755813888)
def q11EdgeS004G001082P08LogY : Rat := ((329881999937 : Rat) / 2528905255489)
theorem q11EdgeS004G001082P08LogK_exact : logRed q11EdgeS004G001082P08LogArgument = q11EdgeS004G001082P08LogK := by
  have hBridge1 : q11EdgeS004G001082P08LogArgument = N3.frac (37053771243304132464187580120525027420977441) (28502332419199200701929519139095086025000000) := rfl
  have hInt2 : (28502332419199200701929519139095086025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2102309637255674656554306629436786142247839 : Int) * 37053771243304132464187580120525027420977441 + (2733057043745407618829450183125556836462010 : Int) * 28502332419199200701929519139095086025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082P08LogArgument.num = (37053771243304132464187580120525027420977441 : Int) ∧ q11EdgeS004G001082P08LogArgument.den = (28502332419199200701929519139095086025000000 : Nat) := N3.canonical hInt2 (-2102309637255674656554306629436786142247839) (2733057043745407618829450183125556836462010) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37053771243304132464187580120525027420977441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37053771243304132464187580120525027420977441 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37053771243304132464187580120525027420977441 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28502332419199200701929519139095086025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28502332419199200701929519139095086025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28502332419199200701929519139095086025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37053771243304132464187580120525027420977441 : Int) * 1 * (28502332419199200701929519139095086025000000 : Int) = (37053771243304132464187580120525027420977441 : Int) * 28502332419199200701929519139095086025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G001082P08LogArgument / pow2z (0 : Int)) = N3.frac (37053771243304132464187580120525027420977441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (37053771243304132464187580120525027420977441 : Int) * 3 ≤ (4 : Int) * 28502332419199200701929519139095086025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2848015946884405415155336194805261837067677 rfl
  have hBridge42 : (q11EdgeS004G001082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt45 : (2 : Int) * 28502332419199200701929519139095086025000000 ≤ (37053771243304132464187580120525027420977441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54156648891513995988703702083384910212932323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G001082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G001082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37053771243304132464187580120525027420977441 : Int) - (Nat.log2 28502332419199200701929519139095086025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G001082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G001082P08LogDown_exact : rdn (q11EdgeS004G001082P08LogArgument / pow2z q11EdgeS004G001082P08LogK) = q11EdgeS004G001082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G001082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P08LogArgument = N3.frac (37053771243304132464187580120525027420977441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37053771243304132464187580120525027420977441 : Int) * 1 * (28502332419199200701929519139095086025000000 : Int) = (37053771243304132464187580120525027420977441 : Int) * 28502332419199200701929519139095086025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P08LogArgument / pow2z q11EdgeS004G001082P08LogK) = N3.frac (37053771243304132464187580120525027420977441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28502332419199200701929519139095086025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1429393627713 : Int) * 28502332419199200701929519139095086025000000 ≤ (37053771243304132464187580120525027420977441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3873084605400882648101510059382352060001216 rfl
  have hInt18 : (37053771243304132464187580120525027420977441 : Int) * 1099511627776 < ((1429393627713 : Int)+1) * 28502332419199200701929519139095086025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24629247813798318053828009079712733964998783 rfl
  have hBridge19 : (rdn (q11EdgeS004G001082P08LogArgument / pow2z q11EdgeS004G001082P08LogK)) = N3.frac (1429393627713) 1099511627776 := root129_rdn_cert (1429393627713 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P08LogDown = N3.frac (1429393627713) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1429393627713 : Int) * 1099511627776 = (1429393627713 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G001082P08LogArgument / pow2z q11EdgeS004G001082P08LogK)) = q11EdgeS004G001082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P08LogUp_exact : rup (q11EdgeS004G001082P08LogArgument / pow2z q11EdgeS004G001082P08LogK) = q11EdgeS004G001082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G001082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P08LogArgument = N3.frac (37053771243304132464187580120525027420977441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37053771243304132464187580120525027420977441 : Int) * 1 * (28502332419199200701929519139095086025000000 : Int) = (37053771243304132464187580120525027420977441 : Int) * 28502332419199200701929519139095086025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P08LogArgument / pow2z q11EdgeS004G001082P08LogK) = N3.frac (37053771243304132464187580120525027420977441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28502332419199200701929519139095086025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1429393627714 : Int)-1) * 28502332419199200701929519139095086025000000 < (37053771243304132464187580120525027420977441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3873084605400882648101510059382352060001215 rfl
  have hInt18 : (37053771243304132464187580120525027420977441 : Int) * 1099511627776 ≤ (1429393627714 : Int) * 28502332419199200701929519139095086025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24629247813798318053828009079712733964998784 rfl
  have hBridge19 : (rup (q11EdgeS004G001082P08LogArgument / pow2z q11EdgeS004G001082P08LogK)) = N3.frac (1429393627714) 1099511627776 := root129_rup_cert (1429393627714 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P08LogUp = N3.frac (714696813857) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1429393627714 : Int) * 549755813888 = (714696813857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G001082P08LogArgument / pow2z q11EdgeS004G001082P08LogK)) = q11EdgeS004G001082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P08LogY_exact : logCoordinate q11EdgeS004G001082P08LogDown = q11EdgeS004G001082P08LogY := by
  have hBridge1 : q11EdgeS004G001082P08LogDown = N3.frac (1429393627713) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1429393627713 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (329881999937 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082P08LogDown - (1 : Rat)) = N3.frac (329881999937) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1429393627713 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2528905255489 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082P08LogDown + (1 : Rat)) = N3.frac (2528905255489) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (329881999937 : Int) * 1099511627776 * (2528905255489 : Int) = (329881999937 : Int) * 1099511627776 * (2528905255489 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082P08LogDown - (1 : Rat)) / (q11EdgeS004G001082P08LogDown + (1 : Rat))) = N3.frac (329881999937) (2528905255489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082P08LogDown = ((q11EdgeS004G001082P08LogDown - (1 : Rat)) / (q11EdgeS004G001082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082P08LogDown = N3.frac (329881999937) (2528905255489) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082P08LogY = N3.frac (329881999937) (2528905255489) := rfl
  have hInt23 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (329881999937 : Int) * 2528905255489 = (329881999937 : Int) * 2528905255489 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082P08LogDown = q11EdgeS004G001082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082P08LogH0 : Rat := ((5326138202626938881298698197167728521490497139109794030260734849773672620525532579691394153473120404816099817337069721380895284 : Rat) / 5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495)
def q11EdgeS004G001082P08LogH1 : Rat := ((278875210665334832386323231890381806770336933426168216437914055719187784674427571203479902201269747781 : Rat) / 828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095)
def q11EdgeS004G001082P08LogH2 : Rat := ((26214837911683389426902585988867361425666050194570373125143815969004688053664 : Rat) / 129479362579215466508191815373235071345799872069247877273947266301090747587695)
def q11EdgeS004G001082P08LogH3 : Rat := ((4103499336438697448296255304634746998540779382024175 : Rat) / 28344152141509758440505924112748282781278449694220213)
def q11EdgeS004G001082P08LogH4 : Rat := ((71328378908580641822956052 : Rat) / 633140817332748552098282979)
def q11EdgeS004G001082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P08LogP1 : Rat := ((108822133882434868003969 : Rat) / 6395361791239884364629121)
def q11EdgeS004G001082P08LogP2 : Rat := ((11842256822726578918222014360936191982199752961 : Rat) / 40900652440851022280672329167024939078323881232641)
def q11EdgeS004G001082P08LogP3 : Rat := ((1288699657432929529905582155435936117413731252522738912749994967502209 : Rat) / 261574469857000942440791546208555699688484590038884600553428820810284338561)
def q11EdgeS004G001082P08LogP4 : Rat := ((140239046655414207986599976277161852248161704189629749144948226915124142484977818649428267521 : Rat) / 1672863370087292686641674368493724216711114163547601672986693816091284558162846039142853053563834881)
def q11EdgeS004G001082P08LogP5 : Rat := ((15261112310680514735980331722385386774315067787916677853012120686995961104049126073088684406488890780581903021790849 : Rat) / 10698566479021057749426620671398395092939578698689540814902299747581161970029835277000973172535496250271641190740834048169601)
def q11EdgeS004G001082P08LogP6 : Rat := ((1660746807067749922576417910055491473837422650648494744187201568283841264955616196450836336721302693464729335868988631791855534016419879681 : Rat) / 68421203280971094637349840622788745652912357502137952544789500026042650438609112957615527193644845586387896470825174465879932565150165357237271550721)
theorem q11EdgeS004G001082P08LogH6_exact : hsum (q11EdgeS004G001082P08LogY ^ 2) 6 0 = q11EdgeS004G001082P08LogH6 := by
  have hBridge1 : q11EdgeS004G001082P08LogY = N3.frac (329881999937) (2528905255489) := rfl
  have hInt2 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (329881999937 : Int) * (329881999937 : Int) * (6395361791239884364629121 : Int) = (108822133882434868003969 : Int) * 2528905255489 * 2528905255489 := rfl
  have hBridge6 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) = N3.frac (108822133882434868003969) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P08LogY ^ 2) = (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) := pow_two q11EdgeS004G001082P08LogY
  have hBridge8 : (q11EdgeS004G001082P08LogY ^ 2) = N3.frac (108822133882434868003969) (6395361791239884364629121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082P08LogH5_exact : hsum (q11EdgeS004G001082P08LogY ^ 2) 5 1 = q11EdgeS004G001082P08LogH5 := by
  have hBridge1 : q11EdgeS004G001082P08LogY = N3.frac (329881999937) (2528905255489) := rfl
  have hInt2 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (329881999937 : Int) * (329881999937 : Int) * (6395361791239884364629121 : Int) = (108822133882434868003969 : Int) * 2528905255489 * 2528905255489 := rfl
  have hBridge6 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) = N3.frac (108822133882434868003969) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P08LogY ^ 2) = (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) := pow_two q11EdgeS004G001082P08LogY
  have hBridge8 : (q11EdgeS004G001082P08LogY ^ 2) = N3.frac (108822133882434868003969) (6395361791239884364629121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108822133882434868003969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6395361791239884364629121 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH6)) = q11EdgeS004G001082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P08LogY ^ 2) 5 0 q11EdgeS004G001082P08LogH6 q11EdgeS004G001082P08LogH5 q11EdgeS004G001082P08LogH6_exact hBridge32
theorem q11EdgeS004G001082P08LogH4_exact : hsum (q11EdgeS004G001082P08LogY ^ 2) 4 2 = q11EdgeS004G001082P08LogH4 := by
  have hBridge1 : q11EdgeS004G001082P08LogY = N3.frac (329881999937) (2528905255489) := rfl
  have hInt2 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (329881999937 : Int) * (329881999937 : Int) * (6395361791239884364629121 : Int) = (108822133882434868003969 : Int) * 2528905255489 * 2528905255489 := rfl
  have hBridge6 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) = N3.frac (108822133882434868003969) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P08LogY ^ 2) = (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) := pow_two q11EdgeS004G001082P08LogY
  have hBridge8 : (q11EdgeS004G001082P08LogY ^ 2) = N3.frac (108822133882434868003969) (6395361791239884364629121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P08LogH4 = N3.frac (71328378908580641822956052) (633140817332748552098282979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70348979703638728010920331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108822133882434868003969 : Int) * (1 : Int) * (70348979703638728010920331 : Int) = (108822133882434868003969 : Int) * 6395361791239884364629121 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH5) = N3.frac (108822133882434868003969) (70348979703638728010920331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70348979703638728010920331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (633140817332748552098282979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70348979703638728010920331 + (108822133882434868003969 : Int) * 9) * (633140817332748552098282979 : Int) = (71328378908580641822956052 : Int) * 9 * 70348979703638728010920331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH5)) = N3.frac (71328378908580641822956052) (633140817332748552098282979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (633140817332748552098282979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (633140817332748552098282979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71328378908580641822956052 : Int) * 633140817332748552098282979 = (71328378908580641822956052 : Int) * 633140817332748552098282979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH5)) = q11EdgeS004G001082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P08LogY ^ 2) 4 1 q11EdgeS004G001082P08LogH5 q11EdgeS004G001082P08LogH4 q11EdgeS004G001082P08LogH5_exact hBridge32
theorem q11EdgeS004G001082P08LogH3_exact : hsum (q11EdgeS004G001082P08LogY ^ 2) 3 3 = q11EdgeS004G001082P08LogH3 := by
  have hBridge1 : q11EdgeS004G001082P08LogY = N3.frac (329881999937) (2528905255489) := rfl
  have hInt2 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (329881999937 : Int) * (329881999937 : Int) * (6395361791239884364629121 : Int) = (108822133882434868003969 : Int) * 2528905255489 * 2528905255489 := rfl
  have hBridge6 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) = N3.frac (108822133882434868003969) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P08LogY ^ 2) = (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) := pow_two q11EdgeS004G001082P08LogY
  have hBridge8 : (q11EdgeS004G001082P08LogY ^ 2) = N3.frac (108822133882434868003969) (6395361791239884364629121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P08LogH3 = N3.frac (4103499336438697448296255304634746998540779382024175) (28344152141509758440505924112748282781278449694220213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P08LogH4 = N3.frac (71328378908580641822956052) (633140817332748552098282979) := rfl
  have hInt19 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (633140817332748552098282979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4049164591644251205786560587535468968754064242031459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108822133882434868003969 : Int) * (71328378908580641822956052 : Int) * (4049164591644251205786560587535468968754064242031459 : Int) = (7762106399206606072813531014182575683816448570388 : Int) * 6395361791239884364629121 * 633140817332748552098282979 := rfl
  have hBridge23 : ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH4) = N3.frac (7762106399206606072813531014182575683816448570388) (4049164591644251205786560587535468968754064242031459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4049164591644251205786560587535468968754064242031459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28344152141509758440505924112748282781278449694220213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4049164591644251205786560587535468968754064242031459 + (7762106399206606072813531014182575683816448570388 : Int) * 7) * (28344152141509758440505924112748282781278449694220213 : Int) = (4103499336438697448296255304634746998540779382024175 : Int) * 7 * 4049164591644251205786560587535468968754064242031459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH4)) = N3.frac (4103499336438697448296255304634746998540779382024175) (28344152141509758440505924112748282781278449694220213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28344152141509758440505924112748282781278449694220213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28344152141509758440505924112748282781278449694220213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4103499336438697448296255304634746998540779382024175 : Int) * 28344152141509758440505924112748282781278449694220213 = (4103499336438697448296255304634746998540779382024175 : Int) * 28344152141509758440505924112748282781278449694220213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH4)) = q11EdgeS004G001082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P08LogY ^ 2) 3 2 q11EdgeS004G001082P08LogH4 q11EdgeS004G001082P08LogH3 q11EdgeS004G001082P08LogH4_exact hBridge32
theorem q11EdgeS004G001082P08LogH2_exact : hsum (q11EdgeS004G001082P08LogY ^ 2) 2 4 = q11EdgeS004G001082P08LogH2 := by
  have hBridge1 : q11EdgeS004G001082P08LogY = N3.frac (329881999937) (2528905255489) := rfl
  have hInt2 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (329881999937 : Int) * (329881999937 : Int) * (6395361791239884364629121 : Int) = (108822133882434868003969 : Int) * 2528905255489 * 2528905255489 := rfl
  have hBridge6 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) = N3.frac (108822133882434868003969) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P08LogY ^ 2) = (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) := pow_two q11EdgeS004G001082P08LogY
  have hBridge8 : (q11EdgeS004G001082P08LogY ^ 2) = N3.frac (108822133882434868003969) (6395361791239884364629121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P08LogH2 = N3.frac (26214837911683389426902585988867361425666050194570373125143815969004688053664) (129479362579215466508191815373235071345799872069247877273947266301090747587695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P08LogH3 = N3.frac (4103499336438697448296255304634746998540779382024175) (28344152141509758440505924112748282781278449694220213) := rfl
  have hInt19 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28344152141509758440505924112748282781278449694220213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25895872515843093301638363074647014269159974413849575454789453260218149517539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108822133882434868003969 : Int) * (4103499336438697448296255304634746998540779382024175 : Int) * (25895872515843093301638363074647014269159974413849575454789453260218149517539 : Int) = (63793079168059225052844582844069431301215156144159534070872541757307707225 : Int) * 6395361791239884364629121 * 28344152141509758440505924112748282781278449694220213 := rfl
  have hBridge23 : ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH3) = N3.frac (63793079168059225052844582844069431301215156144159534070872541757307707225) (25895872515843093301638363074647014269159974413849575454789453260218149517539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25895872515843093301638363074647014269159974413849575454789453260218149517539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129479362579215466508191815373235071345799872069247877273947266301090747587695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25895872515843093301638363074647014269159974413849575454789453260218149517539 + (63793079168059225052844582844069431301215156144159534070872541757307707225 : Int) * 5) * (129479362579215466508191815373235071345799872069247877273947266301090747587695 : Int) = (26214837911683389426902585988867361425666050194570373125143815969004688053664 : Int) * 5 * 25895872515843093301638363074647014269159974413849575454789453260218149517539 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH3)) = N3.frac (26214837911683389426902585988867361425666050194570373125143815969004688053664) (129479362579215466508191815373235071345799872069247877273947266301090747587695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129479362579215466508191815373235071345799872069247877273947266301090747587695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129479362579215466508191815373235071345799872069247877273947266301090747587695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26214837911683389426902585988867361425666050194570373125143815969004688053664 : Int) * 129479362579215466508191815373235071345799872069247877273947266301090747587695 = (26214837911683389426902585988867361425666050194570373125143815969004688053664 : Int) * 129479362579215466508191815373235071345799872069247877273947266301090747587695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH3)) = q11EdgeS004G001082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P08LogY ^ 2) 2 3 q11EdgeS004G001082P08LogH3 q11EdgeS004G001082P08LogH2 q11EdgeS004G001082P08LogH3_exact hBridge32
theorem q11EdgeS004G001082P08LogH1_exact : hsum (q11EdgeS004G001082P08LogY ^ 2) 1 5 = q11EdgeS004G001082P08LogH1 := by
  have hBridge1 : q11EdgeS004G001082P08LogY = N3.frac (329881999937) (2528905255489) := rfl
  have hInt2 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (329881999937 : Int) * (329881999937 : Int) * (6395361791239884364629121 : Int) = (108822133882434868003969 : Int) * 2528905255489 * 2528905255489 := rfl
  have hBridge6 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) = N3.frac (108822133882434868003969) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P08LogY ^ 2) = (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) := pow_two q11EdgeS004G001082P08LogY
  have hBridge8 : (q11EdgeS004G001082P08LogY ^ 2) = N3.frac (108822133882434868003969) (6395361791239884364629121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P08LogH1 = N3.frac (278875210665334832386323231890381806770336933426168216437914055719187784674427571203479902201269747781) (828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P08LogH2 = N3.frac (26214837911683389426902585988867361425666050194570373125143815969004688053664) (129479362579215466508191815373235071345799872069247877273947266301090747587695) := rfl
  have hInt19 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129479362579215466508191815373235071345799872069247877273947266301090747587695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108822133882434868003969 : Int) * (26214837911683389426902585988867361425666050194570373125143815969004688053664 : Int) * (828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095 : Int) = (2852754600931539090446961088917311013003096440813940395109576064125832577557974744909148363236992416 : Int) * 6395361791239884364629121 * 129479362579215466508191815373235071345799872069247877273947266301090747587695 := rfl
  have hBridge23 : ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH2) = N3.frac (2852754600931539090446961088917311013003096440813940395109576064125832577557974744909148363236992416) (828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095 + (2852754600931539090446961088917311013003096440813940395109576064125832577557974744909148363236992416 : Int) * 3) * (828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095 : Int) = (278875210665334832386323231890381806770336933426168216437914055719187784674427571203479902201269747781 : Int) * 3 * 828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH2)) = N3.frac (278875210665334832386323231890381806770336933426168216437914055719187784674427571203479902201269747781) (828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (278875210665334832386323231890381806770336933426168216437914055719187784674427571203479902201269747781 : Int) * 828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095 = (278875210665334832386323231890381806770336933426168216437914055719187784674427571203479902201269747781 : Int) * 828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH2)) = q11EdgeS004G001082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P08LogY ^ 2) 1 4 q11EdgeS004G001082P08LogH2 q11EdgeS004G001082P08LogH1 q11EdgeS004G001082P08LogH2_exact hBridge32
theorem q11EdgeS004G001082P08LogH0_exact : hsum (q11EdgeS004G001082P08LogY ^ 2) 0 6 = q11EdgeS004G001082P08LogH0 := by
  have hBridge1 : q11EdgeS004G001082P08LogY = N3.frac (329881999937) (2528905255489) := rfl
  have hInt2 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (329881999937 : Int) * (329881999937 : Int) * (6395361791239884364629121 : Int) = (108822133882434868003969 : Int) * 2528905255489 * 2528905255489 := rfl
  have hBridge6 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) = N3.frac (108822133882434868003969) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P08LogY ^ 2) = (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) := pow_two q11EdgeS004G001082P08LogY
  have hBridge8 : (q11EdgeS004G001082P08LogY ^ 2) = N3.frac (108822133882434868003969) (6395361791239884364629121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P08LogH0 = N3.frac (5326138202626938881298698197167728521490497139109794030260734849773672620525532579691394153473120404816099817337069721380895284) (5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P08LogH1 = N3.frac (278875210665334832386323231890381806770336933426168216437914055719187784674427571203479902201269747781) (828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095) := rfl
  have hInt19 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108822133882434868003969 : Int) * (278875210665334832386323231890381806770336933426168216437914055719187784674427571203479902201269747781 : Int) * (5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495 : Int) = (30347795511515295332520964825522950485405683258471326884096474720997445360764117575912433068049760931637427920356867536942789 : Int) * 6395361791239884364629121 * 828067368193209879887628812404393487272001510956062828128413438965185856290608789375712261514098266095 := rfl
  have hBridge23 : ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH1) = N3.frac (30347795511515295332520964825522950485405683258471326884096474720997445360764117575912433068049760931637427920356867536942789) (5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495 + (30347795511515295332520964825522950485405683258471326884096474720997445360764117575912433068049760931637427920356867536942789 : Int) * 1) * (5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495 : Int) = (5326138202626938881298698197167728521490497139109794030260734849773672620525532579691394153473120404816099817337069721380895284 : Int) * 1 * 5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH1)) = N3.frac (5326138202626938881298698197167728521490497139109794030260734849773672620525532579691394153473120404816099817337069721380895284) (5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5326138202626938881298698197167728521490497139109794030260734849773672620525532579691394153473120404816099817337069721380895284 : Int) * 5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495 = (5326138202626938881298698197167728521490497139109794030260734849773672620525532579691394153473120404816099817337069721380895284 : Int) * 5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P08LogY ^ 2) * q11EdgeS004G001082P08LogH1)) = q11EdgeS004G001082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P08LogY ^ 2) 0 5 q11EdgeS004G001082P08LogH1 q11EdgeS004G001082P08LogH0 q11EdgeS004G001082P08LogH1_exact hBridge32
theorem q11EdgeS004G001082P08LogP0_exact : (q11EdgeS004G001082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P08LogP0 := by
  have hBridge1 : q11EdgeS004G001082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082P08LogP1_exact : (q11EdgeS004G001082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P08LogP1 := by
  have hBridge1 : q11EdgeS004G001082P08LogP1 = N3.frac (108822133882434868003969) (6395361791239884364629121) := rfl
  have hBridge2 : q11EdgeS004G001082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P08LogY = N3.frac (329881999937) (2528905255489) := rfl
  have hInt4 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (329881999937 : Int) * (329881999937 : Int) * (6395361791239884364629121 : Int) = (108822133882434868003969 : Int) * 2528905255489 * 2528905255489 := rfl
  have hBridge8 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) = N3.frac (108822133882434868003969) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P08LogY ^ 2) = (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) := pow_two q11EdgeS004G001082P08LogY
  have hBridge10 : (q11EdgeS004G001082P08LogY ^ 2) = N3.frac (108822133882434868003969) (6395361791239884364629121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (108822133882434868003969 : Int) * (6395361791239884364629121 : Int) = (108822133882434868003969 : Int) * 1 * 6395361791239884364629121 := rfl
  have hBridge15 : (q11EdgeS004G001082P08LogP0 * (q11EdgeS004G001082P08LogY ^ 2)) = N3.frac (108822133882434868003969) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108822133882434868003969 : Int) * 6395361791239884364629121 = (108822133882434868003969 : Int) * 6395361791239884364629121 := rfl
  have hBridge19 : (q11EdgeS004G001082P08LogP0 * (q11EdgeS004G001082P08LogY ^ 2)) = q11EdgeS004G001082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P08LogY ^ 2) 0 q11EdgeS004G001082P08LogP0 q11EdgeS004G001082P08LogP1 q11EdgeS004G001082P08LogP0_exact hBridge19
theorem q11EdgeS004G001082P08LogP2_exact : (q11EdgeS004G001082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P08LogP2 := by
  have hBridge1 : q11EdgeS004G001082P08LogP2 = N3.frac (11842256822726578918222014360936191982199752961) (40900652440851022280672329167024939078323881232641) := rfl
  have hBridge2 : q11EdgeS004G001082P08LogP1 = N3.frac (108822133882434868003969) (6395361791239884364629121) := rfl
  have hBridge3 : q11EdgeS004G001082P08LogY = N3.frac (329881999937) (2528905255489) := rfl
  have hInt4 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (329881999937 : Int) * (329881999937 : Int) * (6395361791239884364629121 : Int) = (108822133882434868003969 : Int) * 2528905255489 * 2528905255489 := rfl
  have hBridge8 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) = N3.frac (108822133882434868003969) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P08LogY ^ 2) = (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) := pow_two q11EdgeS004G001082P08LogY
  have hBridge10 : (q11EdgeS004G001082P08LogY ^ 2) = N3.frac (108822133882434868003969) (6395361791239884364629121) := hBridge9.trans hBridge8
  have hInt11 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40900652440851022280672329167024939078323881232641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108822133882434868003969 : Int) * (108822133882434868003969 : Int) * (40900652440851022280672329167024939078323881232641 : Int) = (11842256822726578918222014360936191982199752961 : Int) * 6395361791239884364629121 * 6395361791239884364629121 := rfl
  have hBridge15 : (q11EdgeS004G001082P08LogP1 * (q11EdgeS004G001082P08LogY ^ 2)) = N3.frac (11842256822726578918222014360936191982199752961) (40900652440851022280672329167024939078323881232641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40900652440851022280672329167024939078323881232641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40900652440851022280672329167024939078323881232641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11842256822726578918222014360936191982199752961 : Int) * 40900652440851022280672329167024939078323881232641 = (11842256822726578918222014360936191982199752961 : Int) * 40900652440851022280672329167024939078323881232641 := rfl
  have hBridge19 : (q11EdgeS004G001082P08LogP1 * (q11EdgeS004G001082P08LogY ^ 2)) = q11EdgeS004G001082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P08LogY ^ 2) 1 q11EdgeS004G001082P08LogP1 q11EdgeS004G001082P08LogP2 q11EdgeS004G001082P08LogP1_exact hBridge19
theorem q11EdgeS004G001082P08LogP3_exact : (q11EdgeS004G001082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P08LogP3 := by
  have hBridge1 : q11EdgeS004G001082P08LogP3 = N3.frac (1288699657432929529905582155435936117413731252522738912749994967502209) (261574469857000942440791546208555699688484590038884600553428820810284338561) := rfl
  have hBridge2 : q11EdgeS004G001082P08LogP2 = N3.frac (11842256822726578918222014360936191982199752961) (40900652440851022280672329167024939078323881232641) := rfl
  have hBridge3 : q11EdgeS004G001082P08LogY = N3.frac (329881999937) (2528905255489) := rfl
  have hInt4 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (329881999937 : Int) * (329881999937 : Int) * (6395361791239884364629121 : Int) = (108822133882434868003969 : Int) * 2528905255489 * 2528905255489 := rfl
  have hBridge8 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) = N3.frac (108822133882434868003969) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P08LogY ^ 2) = (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) := pow_two q11EdgeS004G001082P08LogY
  have hBridge10 : (q11EdgeS004G001082P08LogY ^ 2) = N3.frac (108822133882434868003969) (6395361791239884364629121) := hBridge9.trans hBridge8
  have hInt11 : (40900652440851022280672329167024939078323881232641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (261574469857000942440791546208555699688484590038884600553428820810284338561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11842256822726578918222014360936191982199752961 : Int) * (108822133882434868003969 : Int) * (261574469857000942440791546208555699688484590038884600553428820810284338561 : Int) = (1288699657432929529905582155435936117413731252522738912749994967502209 : Int) * 40900652440851022280672329167024939078323881232641 * 6395361791239884364629121 := rfl
  have hBridge15 : (q11EdgeS004G001082P08LogP2 * (q11EdgeS004G001082P08LogY ^ 2)) = N3.frac (1288699657432929529905582155435936117413731252522738912749994967502209) (261574469857000942440791546208555699688484590038884600553428820810284338561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (261574469857000942440791546208555699688484590038884600553428820810284338561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (261574469857000942440791546208555699688484590038884600553428820810284338561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1288699657432929529905582155435936117413731252522738912749994967502209 : Int) * 261574469857000942440791546208555699688484590038884600553428820810284338561 = (1288699657432929529905582155435936117413731252522738912749994967502209 : Int) * 261574469857000942440791546208555699688484590038884600553428820810284338561 := rfl
  have hBridge19 : (q11EdgeS004G001082P08LogP2 * (q11EdgeS004G001082P08LogY ^ 2)) = q11EdgeS004G001082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P08LogY ^ 2) 2 q11EdgeS004G001082P08LogP2 q11EdgeS004G001082P08LogP3 q11EdgeS004G001082P08LogP2_exact hBridge19
theorem q11EdgeS004G001082P08LogP4_exact : (q11EdgeS004G001082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P08LogP4 := by
  have hBridge1 : q11EdgeS004G001082P08LogP4 = N3.frac (140239046655414207986599976277161852248161704189629749144948226915124142484977818649428267521) (1672863370087292686641674368493724216711114163547601672986693816091284558162846039142853053563834881) := rfl
  have hBridge2 : q11EdgeS004G001082P08LogP3 = N3.frac (1288699657432929529905582155435936117413731252522738912749994967502209) (261574469857000942440791546208555699688484590038884600553428820810284338561) := rfl
  have hBridge3 : q11EdgeS004G001082P08LogY = N3.frac (329881999937) (2528905255489) := rfl
  have hInt4 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (329881999937 : Int) * (329881999937 : Int) * (6395361791239884364629121 : Int) = (108822133882434868003969 : Int) * 2528905255489 * 2528905255489 := rfl
  have hBridge8 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) = N3.frac (108822133882434868003969) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P08LogY ^ 2) = (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) := pow_two q11EdgeS004G001082P08LogY
  have hBridge10 : (q11EdgeS004G001082P08LogY ^ 2) = N3.frac (108822133882434868003969) (6395361791239884364629121) := hBridge9.trans hBridge8
  have hInt11 : (261574469857000942440791546208555699688484590038884600553428820810284338561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1672863370087292686641674368493724216711114163547601672986693816091284558162846039142853053563834881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1288699657432929529905582155435936117413731252522738912749994967502209 : Int) * (108822133882434868003969 : Int) * (1672863370087292686641674368493724216711114163547601672986693816091284558162846039142853053563834881 : Int) = (140239046655414207986599976277161852248161704189629749144948226915124142484977818649428267521 : Int) * 261574469857000942440791546208555699688484590038884600553428820810284338561 * 6395361791239884364629121 := rfl
  have hBridge15 : (q11EdgeS004G001082P08LogP3 * (q11EdgeS004G001082P08LogY ^ 2)) = N3.frac (140239046655414207986599976277161852248161704189629749144948226915124142484977818649428267521) (1672863370087292686641674368493724216711114163547601672986693816091284558162846039142853053563834881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1672863370087292686641674368493724216711114163547601672986693816091284558162846039142853053563834881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1672863370087292686641674368493724216711114163547601672986693816091284558162846039142853053563834881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140239046655414207986599976277161852248161704189629749144948226915124142484977818649428267521 : Int) * 1672863370087292686641674368493724216711114163547601672986693816091284558162846039142853053563834881 = (140239046655414207986599976277161852248161704189629749144948226915124142484977818649428267521 : Int) * 1672863370087292686641674368493724216711114163547601672986693816091284558162846039142853053563834881 := rfl
  have hBridge19 : (q11EdgeS004G001082P08LogP3 * (q11EdgeS004G001082P08LogY ^ 2)) = q11EdgeS004G001082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P08LogY ^ 2) 3 q11EdgeS004G001082P08LogP3 q11EdgeS004G001082P08LogP4 q11EdgeS004G001082P08LogP3_exact hBridge19
theorem q11EdgeS004G001082P08LogP5_exact : (q11EdgeS004G001082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P08LogP5 := by
  have hBridge1 : q11EdgeS004G001082P08LogP5 = N3.frac (15261112310680514735980331722385386774315067787916677853012120686995961104049126073088684406488890780581903021790849) (10698566479021057749426620671398395092939578698689540814902299747581161970029835277000973172535496250271641190740834048169601) := rfl
  have hBridge2 : q11EdgeS004G001082P08LogP4 = N3.frac (140239046655414207986599976277161852248161704189629749144948226915124142484977818649428267521) (1672863370087292686641674368493724216711114163547601672986693816091284558162846039142853053563834881) := rfl
  have hBridge3 : q11EdgeS004G001082P08LogY = N3.frac (329881999937) (2528905255489) := rfl
  have hInt4 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (329881999937 : Int) * (329881999937 : Int) * (6395361791239884364629121 : Int) = (108822133882434868003969 : Int) * 2528905255489 * 2528905255489 := rfl
  have hBridge8 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) = N3.frac (108822133882434868003969) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P08LogY ^ 2) = (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) := pow_two q11EdgeS004G001082P08LogY
  have hBridge10 : (q11EdgeS004G001082P08LogY ^ 2) = N3.frac (108822133882434868003969) (6395361791239884364629121) := hBridge9.trans hBridge8
  have hInt11 : (1672863370087292686641674368493724216711114163547601672986693816091284558162846039142853053563834881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10698566479021057749426620671398395092939578698689540814902299747581161970029835277000973172535496250271641190740834048169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140239046655414207986599976277161852248161704189629749144948226915124142484977818649428267521 : Int) * (108822133882434868003969 : Int) * (10698566479021057749426620671398395092939578698689540814902299747581161970029835277000973172535496250271641190740834048169601 : Int) = (15261112310680514735980331722385386774315067787916677853012120686995961104049126073088684406488890780581903021790849 : Int) * 1672863370087292686641674368493724216711114163547601672986693816091284558162846039142853053563834881 * 6395361791239884364629121 := rfl
  have hBridge15 : (q11EdgeS004G001082P08LogP4 * (q11EdgeS004G001082P08LogY ^ 2)) = N3.frac (15261112310680514735980331722385386774315067787916677853012120686995961104049126073088684406488890780581903021790849) (10698566479021057749426620671398395092939578698689540814902299747581161970029835277000973172535496250271641190740834048169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10698566479021057749426620671398395092939578698689540814902299747581161970029835277000973172535496250271641190740834048169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10698566479021057749426620671398395092939578698689540814902299747581161970029835277000973172535496250271641190740834048169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15261112310680514735980331722385386774315067787916677853012120686995961104049126073088684406488890780581903021790849 : Int) * 10698566479021057749426620671398395092939578698689540814902299747581161970029835277000973172535496250271641190740834048169601 = (15261112310680514735980331722385386774315067787916677853012120686995961104049126073088684406488890780581903021790849 : Int) * 10698566479021057749426620671398395092939578698689540814902299747581161970029835277000973172535496250271641190740834048169601 := rfl
  have hBridge19 : (q11EdgeS004G001082P08LogP4 * (q11EdgeS004G001082P08LogY ^ 2)) = q11EdgeS004G001082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P08LogY ^ 2) 4 q11EdgeS004G001082P08LogP4 q11EdgeS004G001082P08LogP5 q11EdgeS004G001082P08LogP4_exact hBridge19
theorem q11EdgeS004G001082P08LogP6_exact : (q11EdgeS004G001082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P08LogP6 := by
  have hBridge1 : q11EdgeS004G001082P08LogP6 = N3.frac (1660746807067749922576417910055491473837422650648494744187201568283841264955616196450836336721302693464729335868988631791855534016419879681) (68421203280971094637349840622788745652912357502137952544789500026042650438609112957615527193644845586387896470825174465879932565150165357237271550721) := rfl
  have hBridge2 : q11EdgeS004G001082P08LogP5 = N3.frac (15261112310680514735980331722385386774315067787916677853012120686995961104049126073088684406488890780581903021790849) (10698566479021057749426620671398395092939578698689540814902299747581161970029835277000973172535496250271641190740834048169601) := rfl
  have hBridge3 : q11EdgeS004G001082P08LogY = N3.frac (329881999937) (2528905255489) := rfl
  have hInt4 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (329881999937 : Int) * (329881999937 : Int) * (6395361791239884364629121 : Int) = (108822133882434868003969 : Int) * 2528905255489 * 2528905255489 := rfl
  have hBridge8 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) = N3.frac (108822133882434868003969) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P08LogY ^ 2) = (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) := pow_two q11EdgeS004G001082P08LogY
  have hBridge10 : (q11EdgeS004G001082P08LogY ^ 2) = N3.frac (108822133882434868003969) (6395361791239884364629121) := hBridge9.trans hBridge8
  have hInt11 : (10698566479021057749426620671398395092939578698689540814902299747581161970029835277000973172535496250271641190740834048169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68421203280971094637349840622788745652912357502137952544789500026042650438609112957615527193644845586387896470825174465879932565150165357237271550721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15261112310680514735980331722385386774315067787916677853012120686995961104049126073088684406488890780581903021790849 : Int) * (108822133882434868003969 : Int) * (68421203280971094637349840622788745652912357502137952544789500026042650438609112957615527193644845586387896470825174465879932565150165357237271550721 : Int) = (1660746807067749922576417910055491473837422650648494744187201568283841264955616196450836336721302693464729335868988631791855534016419879681 : Int) * 10698566479021057749426620671398395092939578698689540814902299747581161970029835277000973172535496250271641190740834048169601 * 6395361791239884364629121 := rfl
  have hBridge15 : (q11EdgeS004G001082P08LogP5 * (q11EdgeS004G001082P08LogY ^ 2)) = N3.frac (1660746807067749922576417910055491473837422650648494744187201568283841264955616196450836336721302693464729335868988631791855534016419879681) (68421203280971094637349840622788745652912357502137952544789500026042650438609112957615527193644845586387896470825174465879932565150165357237271550721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68421203280971094637349840622788745652912357502137952544789500026042650438609112957615527193644845586387896470825174465879932565150165357237271550721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68421203280971094637349840622788745652912357502137952544789500026042650438609112957615527193644845586387896470825174465879932565150165357237271550721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1660746807067749922576417910055491473837422650648494744187201568283841264955616196450836336721302693464729335868988631791855534016419879681 : Int) * 68421203280971094637349840622788745652912357502137952544789500026042650438609112957615527193644845586387896470825174465879932565150165357237271550721 = (1660746807067749922576417910055491473837422650648494744187201568283841264955616196450836336721302693464729335868988631791855534016419879681 : Int) * 68421203280971094637349840622788745652912357502137952544789500026042650438609112957615527193644845586387896470825174465879932565150165357237271550721 := rfl
  have hBridge19 : (q11EdgeS004G001082P08LogP5 * (q11EdgeS004G001082P08LogY ^ 2)) = q11EdgeS004G001082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P08LogY ^ 2) 5 q11EdgeS004G001082P08LogP5 q11EdgeS004G001082P08LogP6 q11EdgeS004G001082P08LogP5_exact hBridge19
def q11EdgeS004G001082P08LogPositive : QI := ⟨((288494491271 : Rat) / 1099511627776), ((288494491287 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G001082P08LogPositive_exact : logPos q11EdgeS004G001082P08LogArgument q11EdgeS004G001082P08LogK = q11EdgeS004G001082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082P08LogArgument q11EdgeS004G001082P08LogK q11EdgeS004G001082P08LogDown q11EdgeS004G001082P08LogUp q11EdgeS004G001082P08LogY q11EdgeS004G001082P08LogH0 q11EdgeS004G001082P08LogP6 q11EdgeS004G001082P08LogPositive
    q11EdgeS004G001082P08LogDown_exact q11EdgeS004G001082P08LogUp_exact q11EdgeS004G001082P08LogY_exact q11EdgeS004G001082P08LogH0_exact q11EdgeS004G001082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P08LogDown = N3.frac (1429393627713) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082P08LogUp = N3.frac (714696813857) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G001082P08LogY = N3.frac (329881999937) (2528905255489) := rfl
  have hBridge7 : q11EdgeS004G001082P08LogH0 = N3.frac (5326138202626938881298698197167728521490497139109794030260734849773672620525532579691394153473120404816099817337069721380895284) (5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495) := rfl
  have hBridge8 : q11EdgeS004G001082P08LogP6 = N3.frac (1660746807067749922576417910055491473837422650648494744187201568283841264955616196450836336721302693464729335868988631791855534016419879681) (68421203280971094637349840622788745652912357502137952544789500026042650438609112957615527193644845586387896470825174465879932565150165357237271550721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1429393627713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1429393627712 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2528905255489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2528905255488 rfl
  have hInt15 : (0 : Int) * 2528905255489 ≤ (329881999937 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 329881999937 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G001082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13392552192522425607180251988669020293420389938679500205181283832856547317682986615357681917563294441243730094305283629336791000105553995055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (329881999937 : Int) * (5326138202626938881298698197167728521490497139109794030260734849773672620525532579691394153473120404816099817337069721380895284 : Int) * (13392552192522425607180251988669020293420389938679500205181283832856547317682986615357681917563294441243730094305283629336791000105553995055 : Int) = (1756997122223433145275080009156266633704761280389915754526554709806612375868462363360647933615462073712738054439372945336337105629491597108 : Int) * 2528905255489 * 5295790407115423585966177232342205571005091455851322703376638375052675175164768462115481720405070643884462389416712853843952495 := rfl
  have hBridge21 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogH0) = N3.frac (1756997122223433145275080009156266633704761280389915754526554709806612375868462363360647933615462073712738054439372945336337105629491597108) (13392552192522425607180251988669020293420389938679500205181283832856547317682986615357681917563294441243730094305283629336791000105553995055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (13392552192522425607180251988669020293420389938679500205181283832856547317682986615357681917563294441243730094305283629336791000105553995055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13392552192522425607180251988669020293420389938679500205181283832856547317682986615357681917563294441243730094305283629336791000105553995055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1756997122223433145275080009156266633704761280389915754526554709806612375868462363360647933615462073712738054439372945336337105629491597108 : Int) * (13392552192522425607180251988669020293420389938679500205181283832856547317682986615357681917563294441243730094305283629336791000105553995055 : Int) = (3513994244446866290550160018312533267409522560779831509053109419613224751736924726721295867230924147425476108878745890672674211258983194216 : Int) * 1 * 13392552192522425607180251988669020293420389938679500205181283832856547317682986615357681917563294441243730094305283629336791000105553995055 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogH0)) = N3.frac (3513994244446866290550160018312533267409522560779831509053109419613224751736924726721295867230924147425476108878745890672674211258983194216) (13392552192522425607180251988669020293420389938679500205181283832856547317682986615357681917563294441243730094305283629336791000105553995055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68421203280971094637349840622788745652912357502137952544789500026042650438609112957615527193644845586387896470825174465879932565150165357237271550721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (173030740564129011135891196502047003701052163565869484744004248279083961061061496713882355225877845404772237345209419267289089976869170060394719166169361727157569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (329881999937 : Int) * (1660746807067749922576417910055491473837422650648494744187201568283841264955616196450836336721302693464729335868988631791855534016419879681 : Int) * (173030740564129011135891196502047003701052163565869484744004248279083961061061496713882355225877845404772237345209419267289089976869170060394719166169361727157569 : Int) = (547850478104496431114085647882611310038940695989469116211107258864816425364206582425390972053894085912089773086855759673014603469517724105893189580097 : Int) * 2528905255489 * 68421203280971094637349840622788745652912357502137952544789500026042650438609112957615527193644845586387896470825174465879932565150165357237271550721 := rfl
  have hBridge31 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogP6) = N3.frac (547850478104496431114085647882611310038940695989469116211107258864816425364206582425390972053894085912089773086855759673014603469517724105893189580097) (173030740564129011135891196502047003701052163565869484744004248279083961061061496713882355225877845404772237345209419267289089976869170060394719166169361727157569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2528905255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (329881999937 : Int) * (329881999937 : Int) * (6395361791239884364629121 : Int) = (108822133882434868003969 : Int) * 2528905255489 * 2528905255489 := rfl
  have hBridge36 : (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) = N3.frac (108822133882434868003969) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G001082P08LogY ^ 2) = (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogY) := pow_two q11EdgeS004G001082P08LogY
  have hBridge38 : (q11EdgeS004G001082P08LogY ^ 2) = N3.frac (108822133882434868003969) (6395361791239884364629121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6395361791239884364629121 - (108822133882434868003969 : Int) * 1) * (6395361791239884364629121 : Int) = (6286539657357449496625152 : Int) * 1 * 6395361791239884364629121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G001082P08LogY ^ 2)) = N3.frac (6286539657357449496625152) (6395361791239884364629121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (173030740564129011135891196502047003701052163565869484744004248279083961061061496713882355225877845404772237345209419267289089976869170060394719166169361727157569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6395361791239884364629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (170086485801053916123462979523767202403247970561272287125229453644939308508420371194606352195014058630650028995364074711839356950793696574869210476295320269488128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6286539657357449496625152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (547850478104496431114085647882611310038940695989469116211107258864816425364206582425390972053894085912089773086855759673014603469517724105893189580097 : Int) * 6395361791239884364629121 * (170086485801053916123462979523767202403247970561272287125229453644939308508420371194606352195014058630650028995364074711839356950793696574869210476295320269488128 : Int) = (547850478104496431114085647882611310038940695989469116211107258864816425364206582425390972053894085912089773086855759673014603469517724105893189580097 : Int) * 173030740564129011135891196502047003701052163565869484744004248279083961061061496713882355225877845404772237345209419267289089976869170060394719166169361727157569 * (6286539657357449496625152 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogP6) / ((1 : Rat) - (q11EdgeS004G001082P08LogY ^ 2))) = N3.frac (547850478104496431114085647882611310038940695989469116211107258864816425364206582425390972053894085912089773086855759673014603469517724105893189580097) (170086485801053916123462979523767202403247970561272287125229453644939308508420371194606352195014058630650028995364074711839356950793696574869210476295320269488128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (170086485801053916123462979523767202403247970561272287125229453644939308508420371194606352195014058630650028995364074711839356950793696574869210476295320269488128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (85043242900526958061731489761883601201623985280636143562614726822469654254210185597303176097507029315325014497682037355919678475396848287434605238147660134744064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (547850478104496431114085647882611310038940695989469116211107258864816425364206582425390972053894085912089773086855759673014603469517724105893189580097 : Int) * (85043242900526958061731489761883601201623985280636143562614726822469654254210185597303176097507029315325014497682037355919678475396848287434605238147660134744064 : Int) = (547850478104496431114085647882611310038940695989469116211107258864816425364206582425390972053894085912089773086855759673014603469517724105893189580097 : Int) * 1 * 170086485801053916123462979523767202403247970561272287125229453644939308508420371194606352195014058630650028995364074711839356950793696574869210476295320269488128 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogP6) / ((1 : Rat) - (q11EdgeS004G001082P08LogY ^ 2)))) = N3.frac (547850478104496431114085647882611310038940695989469116211107258864816425364206582425390972053894085912089773086855759673014603469517724105893189580097) (85043242900526958061731489761883601201623985280636143562614726822469654254210185597303176097507029315325014497682037355919678475396848287434605238147660134744064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G001082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G001082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G001082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G001082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((714696813857 : Int) * 1099511627776 - (1429393627713 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G001082P08LogUp - q11EdgeS004G001082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1429393627713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1429393627713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1429393627713 : Int) = (1 : Int) * 1099511627776 * (1429393627713 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G001082P08LogUp - q11EdgeS004G001082P08LogDown) / q11EdgeS004G001082P08LogDown) = N3.frac (1) (1429393627713) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (13392552192522425607180251988669020293420389938679500205181283832856547317682986615357681917563294441243730094305283629336791000105553995055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (85043242900526958061731489761883601201623985280636143562614726822469654254210185597303176097507029315325014497682037355919678475396848287434605238147660134744064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3513994244446866290550160018312533267409522560779831509053109419613224751736924726721295867230924147425476108878745890672674211258983194216 : Int) * 85043242900526958061731489761883601201623985280636143562614726822469654254210185597303176097507029315325014497682037355919678475396848287434605238147660134744064 - (547850478104496431114085647882611310038940695989469116211107258864816425364206582425390972053894085912089773086855759673014603469517724105893189580097 : Int) * 13392552192522425607180251988669020293420389938679500205181283832856547317682986615357681917563294441243730094305283629336791000105553995055) * (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 : Int) = (3681810695483113410902971253375938905138857243921156033424988408050396907332192971163314181221763545697277195270321632678940952899215589888853195634853486547037467 : Int) * 13392552192522425607180251988669020293420389938679500205181283832856547317682986615357681917563294441243730094305283629336791000105553995055 * 85043242900526958061731489761883601201623985280636143562614726822469654254210185597303176097507029315325014497682037355919678475396848287434605238147660134744064 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogP6) / ((1 : Rat) - (q11EdgeS004G001082P08LogY ^ 2))))) = N3.frac (3681810695483113410902971253375938905138857243921156033424988408050396907332192971163314181221763545697277195270321632678940952899215589888853195634853486547037467) (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G001082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3681810695483113410902971253375938905138857243921156033424988408050396907332192971163314181221763545697277195270321632678940952899215589888853195634853486547037467 : Int) * 1 + (0 : Int) * 14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560) * (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 : Int) = (3681810695483113410902971253375938905138857243921156033424988408050396907332192971163314181221763545697277195270321632678940952899215589888853195634853486547037467 : Int) * 14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogP6) / ((1 : Rat) - (q11EdgeS004G001082P08LogY ^ 2))))) + ((q11EdgeS004G001082P08LogK : Rat) * L2.lo)) = N3.frac (3681810695483113410902971253375938905138857243921156033424988408050396907332192971163314181221763545697277195270321632678940952899215589888853195634853486547037467) (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (13392552192522425607180251988669020293420389938679500205181283832856547317682986615357681917563294441243730094305283629336791000105553995055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (85043242900526958061731489761883601201623985280636143562614726822469654254210185597303176097507029315325014497682037355919678475396848287434605238147660134744064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3513994244446866290550160018312533267409522560779831509053109419613224751736924726721295867230924147425476108878745890672674211258983194216 : Int) * 85043242900526958061731489761883601201623985280636143562614726822469654254210185597303176097507029315325014497682037355919678475396848287434605238147660134744064 + (547850478104496431114085647882611310038940695989469116211107258864816425364206582425390972053894085912089773086855759673014603469517724105893189580097 : Int) * 13392552192522425607180251988669020293420389938679500205181283832856547317682986615357681917563294441243730094305283629336791000105553995055) * (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 : Int) = (3681810695663904068677455075643587168940118976234006463101513216400062302757582391533502353422142566475062243621311257797603353591310409033794044589798239108469477 : Int) * 13392552192522425607180251988669020293420389938679500205181283832856547317682986615357681917563294441243730094305283629336791000105553995055 * 85043242900526958061731489761883601201623985280636143562614726822469654254210185597303176097507029315325014497682037355919678475396848287434605238147660134744064 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogP6) / ((1 : Rat) - (q11EdgeS004G001082P08LogY ^ 2))))) = N3.frac (3681810695663904068677455075643587168940118976234006463101513216400062302757582391533502353422142566475062243621311257797603353591310409033794044589798239108469477) (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1429393627713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3681810695663904068677455075643587168940118976234006463101513216400062302757582391533502353422142566475062243621311257797603353591310409033794044589798239108469477 : Int) * 1429393627713 + (1 : Int) * 14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560) * (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 : Int) = (3681810695673720913251638655586743584951787866641021016490943983129769635675071441302278878223604663572159616231045301841565753852090049100360954363745694378234597 : Int) * 14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 * 1429393627713 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogP6) / ((1 : Rat) - (q11EdgeS004G001082P08LogY ^ 2))))) + ((q11EdgeS004G001082P08LogUp - q11EdgeS004G001082P08LogDown) / q11EdgeS004G001082P08LogDown)) = N3.frac (3681810695673720913251638655586743584951787866641021016490943983129769635675071441302278878223604663572159616231045301841565753852090049100360954363745694378234597) (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G001082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3681810695673720913251638655586743584951787866641021016490943983129769635675071441302278878223604663572159616231045301841565753852090049100360954363745694378234597 : Int) * 1 + (0 : Int) * 14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560) * (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 : Int) = (3681810695673720913251638655586743584951787866641021016490943983129769635675071441302278878223604663572159616231045301841565753852090049100360954363745694378234597 : Int) * 14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogP6) / ((1 : Rat) - (q11EdgeS004G001082P08LogY ^ 2))))) + ((q11EdgeS004G001082P08LogUp - q11EdgeS004G001082P08LogDown) / q11EdgeS004G001082P08LogDown)) + ((q11EdgeS004G001082P08LogK : Rat) * L2.hi)) = N3.frac (3681810695673720913251638655586743584951787866641021016490943983129769635675071441302278878223604663572159616231045301841565753852090049100360954363745694378234597) (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (288494491271 : Int) * 14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 ≤ (3681810695483113410902971253375938905138857243921156033424988408050396907332192971163314181221763545697277195270321632678940952899215589888853195634853486547037467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10829485208679040672147035723859450698401144596736039307954302299597036664443679192580998811246982150391115697595498371917144686413710773457167575522733779564101632 rfl
  have hInt114 : (3681810695483113410902971253375938905138857243921156033424988408050396907332192971163314181221763545697277195270321632678940952899215589888853195634853486547037467 : Int) * 1099511627776 < ((288494491271 : Int)+1) * 14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3202649869907907408038660086851343499866812974568924379877127626110456287501001430974025244841677686637511694522037791809602262026769193969542288771630142668668927 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogP6) / ((1 : Rat) - (q11EdgeS004G001082P08LogY ^ 2))))) + ((q11EdgeS004G001082P08LogK : Rat) * L2.lo))) = N3.frac (288494491271) 1099511627776 := root129_rdn_cert (288494491271 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((288494491287 : Int)-1) * 14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 < (3681810695673720913251638655586743584951787866641021016490943983129769635675071441302278878223604663572159616231045301841565753852090049100360954363745694378234597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9922624203575857978592753159111373884057857008953073514906142355285200145111152763148592353456545170094648059761345672458932973627124533314263724829325987112026111 rfl
  have hInt118 : (3681810695673720913251638655586743584951787866641021016490943983129769635675071441302278878223604663572159616231045301841565753852090049100360954363745694378234597 : Int) * 1099511627776 ≤ (288494491287 : Int) * 14032135078586948080185695810710794198267957571304963687831429925707492951944680623555024056088659837028627392117536163726746948440479967426709864294363922232770560 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4109510875011090101592942651599420314210100562351890172925287570422292806833527860406431702632114666933979332356190491267813974813355434112446139465037935120744448 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogP6) / ((1 : Rat) - (q11EdgeS004G001082P08LogY ^ 2))))) + ((q11EdgeS004G001082P08LogUp - q11EdgeS004G001082P08LogDown) / q11EdgeS004G001082P08LogDown)) + ((q11EdgeS004G001082P08LogK : Rat) * L2.hi))) = N3.frac (288494491287) 1099511627776 := root129_rup_cert (288494491287 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G001082P08LogPositive.lo = N3.frac (288494491271) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G001082P08LogPositive.hi = N3.frac (288494491287) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (288494491271 : Int) * 1099511627776 = (288494491271 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogP6) / ((1 : Rat) - (q11EdgeS004G001082P08LogY ^ 2))))) + ((q11EdgeS004G001082P08LogK : Rat) * L2.lo))) = q11EdgeS004G001082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (288494491287 : Int) * 1099511627776 = (288494491287 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P08LogY * q11EdgeS004G001082P08LogP6) / ((1 : Rat) - (q11EdgeS004G001082P08LogY ^ 2))))) + ((q11EdgeS004G001082P08LogUp - q11EdgeS004G001082P08LogDown) / q11EdgeS004G001082P08LogDown)) + ((q11EdgeS004G001082P08LogK : Rat) * L2.hi))) = q11EdgeS004G001082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G001082P08LogValue : QI := ⟨((288494491271 : Rat) / 1099511627776), ((288494491287 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G001082P08LogValue_exact : logI q11EdgeS004G001082P08LogArgument = q11EdgeS004G001082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082P08LogArgument q11EdgeS004G001082P08LogK q11EdgeS004G001082P08LogPositive q11EdgeS004G001082P08LogValue q11EdgeS004G001082P08LogK_exact q11EdgeS004G001082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P08LogArgument = N3.frac (37053771243304132464187580120525027420977441) (28502332419199200701929519139095086025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt7 : (0 : Int) * 28502332419199200701929519139095086025000000 < (37053771243304132464187580120525027420977441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37053771243304132464187580120525027420977440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P08LogPositive.lo = N3.frac (288494491271) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G001082P08LogPositive.hi = N3.frac (288494491287) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G001082P08LogValue.lo = N3.frac (288494491271) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G001082P08LogValue.hi = N3.frac (288494491287) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (288494491271 : Int) * 1099511627776 = (288494491271 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G001082P08LogPositive.lo = q11EdgeS004G001082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (288494491287 : Int) * 1099511627776 = (288494491287 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G001082P08LogPositive.hi = q11EdgeS004G001082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082P08AtanMagnitude : Rat := ((5307671646818550506479 : Rat) / 2980334365950000000000)
def q11EdgeS004G001082P08AtanReduced : Rat := ((2980334365950000000000 : Rat) / 5307671646818550506479)
def q11EdgeS004G001082P08AtanRatio : Rat := ((652997085081449493521 : Rat) / 13595677659587101012958)
def q11EdgeS004G001082P08AtanDown : Rat := ((6601159445 : Rat) / 137438953472)
def q11EdgeS004G001082P08AtanUp : Rat := ((52809275561 : Rat) / 1099511627776)
def q11EdgeS004G001082P08AtanIndex : Nat := 2
theorem q11EdgeS004G001082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082P08AtanArgument = q11EdgeS004G001082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082P08AtanArgument = N3.frac (5307671646818550506479) (2980334365950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt5 : (0 : Int) * 2980334365950000000000 ≤ (5307671646818550506479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5307671646818550506479 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082P08AtanMagnitude = N3.frac (5307671646818550506479) (2980334365950000000000) := rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5307671646818550506479 : Int) * 2980334365950000000000 = (5307671646818550506479 : Int) * 2980334365950000000000 := rfl
  have hBridge11 : q11EdgeS004G001082P08AtanArgument = q11EdgeS004G001082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082P08AtanMagnitude = q11EdgeS004G001082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G001082P08AtanMagnitude = N3.frac (5307671646818550506479) (2980334365950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt5 : (1 : Int) * 2980334365950000000000 < (5307671646818550506479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2327337280868550506478 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G001082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5307671646818550506479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5307671646818550506479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2980334365950000000000 * (5307671646818550506479 : Int) = (2980334365950000000000 : Int) * 1 * (5307671646818550506479 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G001082P08AtanMagnitude) = N3.frac (2980334365950000000000) (5307671646818550506479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G001082P08AtanReduced = N3.frac (2980334365950000000000) (5307671646818550506479) := rfl
  have hInt14 : (5307671646818550506479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5307671646818550506479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2980334365950000000000 : Int) * 5307671646818550506479 = (2980334365950000000000 : Int) * 5307671646818550506479 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G001082P08AtanMagnitude) = q11EdgeS004G001082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G001082P08AtanIndex_exact : atIdx q11EdgeS004G001082P08AtanReduced = q11EdgeS004G001082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G001082P08AtanReduced = N3.frac (2980334365950000000000) (5307671646818550506479) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5307671646818550506479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5307671646818550506478 rfl
  have hInt12 : (1 : Int) * 5307671646818550506479 ≤ (2980334365950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18535003280781449493521 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5307671646818550506479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5307671646818550506478 rfl
  have hInt24 : (3 : Int) * 5307671646818550506479 ≤ (2980334365950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7919659987144348480563 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (5307671646818550506479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5307671646818550506478 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2980334365950000000000 : Int) * 8 < (5 : Int) * 5307671646818550506479 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2695683306492752532394 rfl
  have hBridge37 : q11EdgeS004G001082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G001082P08AtanIndex]
theorem q11EdgeS004G001082P08AtanRatio_exact : (q11EdgeS004G001082P08AtanReduced - (q11EdgeS004G001082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082P08AtanReduced * ((q11EdgeS004G001082P08AtanIndex : Rat) / 4)) = q11EdgeS004G001082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G001082P08AtanReduced = N3.frac (2980334365950000000000) (5307671646818550506479) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G001082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G001082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G001082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5307671646818550506479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10615343293637101012958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2980334365950000000000 : Int) * 2 - (1 : Int) * 5307671646818550506479) * (10615343293637101012958 : Int) = (652997085081449493521 : Int) * 5307671646818550506479 * 2 := rfl
  have hBridge16 : (q11EdgeS004G001082P08AtanReduced - ((q11EdgeS004G001082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (652997085081449493521) (10615343293637101012958) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5307671646818550506479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5307671646818550506479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2980334365950000000000 : Int) * (1 : Int) * (5307671646818550506479 : Int) = (1490167182975000000000 : Int) * 5307671646818550506479 * 2 := rfl
  have hBridge22 : (q11EdgeS004G001082P08AtanReduced * ((q11EdgeS004G001082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1490167182975000000000) (5307671646818550506479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5307671646818550506479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5307671646818550506479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5307671646818550506479 + (1490167182975000000000 : Int) * 1) * (5307671646818550506479 : Int) = (6797838829793550506479 : Int) * 1 * 5307671646818550506479 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082P08AtanReduced * ((q11EdgeS004G001082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6797838829793550506479) (5307671646818550506479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10615343293637101012958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5307671646818550506479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13595677659587101012958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6797838829793550506479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (652997085081449493521 : Int) * 5307671646818550506479 * (13595677659587101012958 : Int) = (652997085081449493521 : Int) * 10615343293637101012958 * (6797838829793550506479 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082P08AtanReduced - ((q11EdgeS004G001082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P08AtanReduced * ((q11EdgeS004G001082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (652997085081449493521) (13595677659587101012958) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082P08AtanRatio = N3.frac (652997085081449493521) (13595677659587101012958) := rfl
  have hInt35 : (13595677659587101012958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13595677659587101012958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (652997085081449493521 : Int) * 13595677659587101012958 = (652997085081449493521 : Int) * 13595677659587101012958 := rfl
  have hBridge38 : ((q11EdgeS004G001082P08AtanReduced - ((q11EdgeS004G001082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P08AtanReduced * ((q11EdgeS004G001082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082P08AtanDown_exact : rdn q11EdgeS004G001082P08AtanRatio = q11EdgeS004G001082P08AtanDown := by
  have hBridge1 : q11EdgeS004G001082P08AtanRatio = N3.frac (652997085081449493521) (13595677659587101012958) := rfl
  have hInt2 : 0 < (13595677659587101012958 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52809275560 : Int) * 13595677659587101012958 ≤ (652997085081449493521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 816604947951322932816 rfl
  have hInt4 : (652997085081449493521 : Int) * 1099511627776 < ((52809275560 : Int)+1) * 13595677659587101012958 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12779072711635778080141 rfl
  have hBridge5 : (rdn q11EdgeS004G001082P08AtanRatio) = N3.frac (52809275560) 1099511627776 := root129_rdn_cert (52809275560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P08AtanDown = N3.frac (6601159445) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52809275560 : Int) * 137438953472 = (6601159445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082P08AtanRatio) = q11EdgeS004G001082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082P08AtanUp_exact : rup q11EdgeS004G001082P08AtanRatio = q11EdgeS004G001082P08AtanUp := by
  have hBridge1 : q11EdgeS004G001082P08AtanRatio = N3.frac (652997085081449493521) (13595677659587101012958) := rfl
  have hInt2 : 0 < (13595677659587101012958 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52809275561 : Int)-1) * 13595677659587101012958 < (652997085081449493521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816604947951322932815 rfl
  have hInt4 : (652997085081449493521 : Int) * 1099511627776 ≤ (52809275561 : Int) * 13595677659587101012958 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12779072711635778080142 rfl
  have hBridge5 : (rup q11EdgeS004G001082P08AtanRatio) = N3.frac (52809275561) 1099511627776 := root129_rup_cert (52809275561 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P08AtanUp = N3.frac (52809275561) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52809275561 : Int) * 1099511627776 = (52809275561 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082P08AtanRatio) = q11EdgeS004G001082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082P08AtanH0 : Rat := ((1665321203996885883119876933583352022474461747619794697561016673016658912818906952461599622710048201261455450980057 : Rat) / (693 * 2 ^ 370))
def q11EdgeS004G001082P08AtanH1 : Rat := ((29369067460756578425762469944555035049005430546329861975158102068084661639252364879582910431 : Rat) / (693 * 2 ^ 296))
def q11EdgeS004G001082P08AtanH2 : Rat := ((4663128189562862018053570633717028586138850548563534695566412162526797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G001082P08AtanH3 : Rat := ((35261120221428592497973527920203038683769215119 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G001082P08AtanH4 : Rat := ((207391947492099575030399 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G001082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P08AtanP1 : Rat := ((43575306018312708025 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G001082P08AtanP2 : Rat := ((1898807294589599712091416575208899400625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G001082P08AtanP3 : Rat := ((82741108931546255453454878967353979155896994355243127515625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G001082P08AtanP4 : Rat := ((3605469141986674904066591396096596828076700160613869600493019678331484250390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G001082P08AtanP5 : Rat := ((157109421201652710557571610420642785735765703377708248032373482106568061064815994148539507822265625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G001082P08AtanP6 : Rat := ((6846091107222003526718224276882941959790704436990582612499299828930364196296185615787164407636930709582603984619140625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G001082P08AtanH6_exact : hsum (-q11EdgeS004G001082P08AtanDown ^ 2) 6 0 = q11EdgeS004G001082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G001082P08AtanDown = N3.frac (6601159445) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6601159445 : Int) * (6601159445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (43575306018312708025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P08AtanDown ^ 2) = (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) := pow_two q11EdgeS004G001082P08AtanDown
  have hBridge8 : (q11EdgeS004G001082P08AtanDown ^ 2) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P08AtanDown ^ 2)) = N3.frac (-43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082P08AtanH5_exact : hsum (-q11EdgeS004G001082P08AtanDown ^ 2) 5 1 = q11EdgeS004G001082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G001082P08AtanDown = N3.frac (6601159445) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6601159445 : Int) * (6601159445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (43575306018312708025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P08AtanDown ^ 2) = (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) := pow_two q11EdgeS004G001082P08AtanDown
  have hBridge8 : (q11EdgeS004G001082P08AtanDown ^ 2) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P08AtanDown ^ 2)) = N3.frac (-43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-43575306018312708025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH6)) = q11EdgeS004G001082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P08AtanDown ^ 2) 5 0 q11EdgeS004G001082P08AtanH6 q11EdgeS004G001082P08AtanH5 q11EdgeS004G001082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ef4fa7841e8fd297 : q11EdgeS004G001082P08AtanH4 = N3.frac (207391947492099575030399) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P08AtanH4_exact : hsum (-q11EdgeS004G001082P08AtanDown ^ 2) 4 2 = q11EdgeS004G001082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G001082P08AtanDown = N3.frac (6601159445) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6601159445 : Int) * (6601159445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (43575306018312708025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P08AtanDown ^ 2) = (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) := pow_two q11EdgeS004G001082P08AtanDown
  have hBridge8 : (q11EdgeS004G001082P08AtanDown ^ 2) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P08AtanDown ^ 2)) = N3.frac (-43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P08AtanH4 = N3.frac (207391947492099575030399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ef4fa7841e8fd297
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-43575306018312708025 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-43575306018312708025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH5) = N3.frac (-43575306018312708025) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-43575306018312708025 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207391947492099575030399 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH5)) = N3.frac (207391947492099575030399) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207391947492099575030399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207391947492099575030399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH5)) = q11EdgeS004G001082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P08AtanDown ^ 2) 4 1 q11EdgeS004G001082P08AtanH5 q11EdgeS004G001082P08AtanH4 q11EdgeS004G001082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2534977ed49a3bac : q11EdgeS004G001082P08AtanH3 = N3.frac (35261120221428592497973527920203038683769215119) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P08AtanH3_exact : hsum (-q11EdgeS004G001082P08AtanDown ^ 2) 3 3 = q11EdgeS004G001082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G001082P08AtanDown = N3.frac (6601159445) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6601159445 : Int) * (6601159445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (43575306018312708025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P08AtanDown ^ 2) = (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) := pow_two q11EdgeS004G001082P08AtanDown
  have hBridge8 : (q11EdgeS004G001082P08AtanDown ^ 2) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P08AtanDown ^ 2)) = N3.frac (-43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P08AtanH3 = N3.frac (35261120221428592497973527920203038683769215119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2534977ed49a3bac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P08AtanH4 = N3.frac (207391947492099575030399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ef4fa7841e8fd297
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-43575306018312708025 : Int) * (207391947492099575030399 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-9037167577702079745578546238852277386251975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH4) = N3.frac (-9037167577702079745578546238852277386251975) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-9037167577702079745578546238852277386251975 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35261120221428592497973527920203038683769215119 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH4)) = N3.frac (35261120221428592497973527920203038683769215119) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35261120221428592497973527920203038683769215119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35261120221428592497973527920203038683769215119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH4)) = q11EdgeS004G001082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P08AtanDown ^ 2) 3 2 q11EdgeS004G001082P08AtanH4 q11EdgeS004G001082P08AtanH3 q11EdgeS004G001082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_28127614c2152bba : q11EdgeS004G001082P08AtanH2 = N3.frac (4663128189562862018053570633717028586138850548563534695566412162526797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P08AtanH2_exact : hsum (-q11EdgeS004G001082P08AtanDown ^ 2) 2 4 = q11EdgeS004G001082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G001082P08AtanDown = N3.frac (6601159445) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6601159445 : Int) * (6601159445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (43575306018312708025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P08AtanDown ^ 2) = (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) := pow_two q11EdgeS004G001082P08AtanDown
  have hBridge8 : (q11EdgeS004G001082P08AtanDown ^ 2) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P08AtanDown ^ 2)) = N3.frac (-43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P08AtanH2 = N3.frac (4663128189562862018053570633717028586138850548563534695566412162526797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_28127614c2152bba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P08AtanH3 = N3.frac (35261120221428592497973527920203038683769215119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2534977ed49a3bac
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-43575306018312708025 : Int) * (35261120221428592497973527920203038683769215119 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1536514104197265274497946021824485613756944528323897356957662629975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH3) = N3.frac (-1536514104197265274497946021824485613756944528323897356957662629975) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1536514104197265274497946021824485613756944528323897356957662629975 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4663128189562862018053570633717028586138850548563534695566412162526797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH3)) = N3.frac (4663128189562862018053570633717028586138850548563534695566412162526797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4663128189562862018053570633717028586138850548563534695566412162526797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4663128189562862018053570633717028586138850548563534695566412162526797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH3)) = q11EdgeS004G001082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P08AtanDown ^ 2) 2 3 q11EdgeS004G001082P08AtanH3 q11EdgeS004G001082P08AtanH2 q11EdgeS004G001082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0051de8f001ed98f : q11EdgeS004G001082P08AtanH1 = N3.frac (29369067460756578425762469944555035049005430546329861975158102068084661639252364879582910431) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P08AtanH1_exact : hsum (-q11EdgeS004G001082P08AtanDown ^ 2) 1 5 = q11EdgeS004G001082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G001082P08AtanDown = N3.frac (6601159445) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6601159445 : Int) * (6601159445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (43575306018312708025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P08AtanDown ^ 2) = (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) := pow_two q11EdgeS004G001082P08AtanDown
  have hBridge8 : (q11EdgeS004G001082P08AtanDown ^ 2) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P08AtanDown ^ 2)) = N3.frac (-43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P08AtanH1 = N3.frac (29369067460756578425762469944555035049005430546329861975158102068084661639252364879582910431) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0051de8f001ed98f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P08AtanH2 = N3.frac (4663128189562862018053570633717028586138850548563534695566412162526797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_28127614c2152bba
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-43575306018312708025 : Int) * (4663128189562862018053570633717028586138850548563534695566412162526797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-40639447572564444738214681855362151175144387222092643401175669469218376080808815939889185 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH2) = N3.frac (-40639447572564444738214681855362151175144387222092643401175669469218376080808815939889185) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-40639447572564444738214681855362151175144387222092643401175669469218376080808815939889185 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29369067460756578425762469944555035049005430546329861975158102068084661639252364879582910431 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH2)) = N3.frac (29369067460756578425762469944555035049005430546329861975158102068084661639252364879582910431) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29369067460756578425762469944555035049005430546329861975158102068084661639252364879582910431 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29369067460756578425762469944555035049005430546329861975158102068084661639252364879582910431 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH2)) = q11EdgeS004G001082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P08AtanDown ^ 2) 1 4 q11EdgeS004G001082P08AtanH2 q11EdgeS004G001082P08AtanH1 q11EdgeS004G001082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_03c39a5aa2f8b70f : q11EdgeS004G001082P08AtanH0 = N3.frac (1665321203996885883119876933583352022474461747619794697561016673016658912818906952461599622710048201261455450980057) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P08AtanH0_exact : hsum (-q11EdgeS004G001082P08AtanDown ^ 2) 0 6 = q11EdgeS004G001082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G001082P08AtanDown = N3.frac (6601159445) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6601159445 : Int) * (6601159445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (43575306018312708025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P08AtanDown ^ 2) = (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) := pow_two q11EdgeS004G001082P08AtanDown
  have hBridge8 : (q11EdgeS004G001082P08AtanDown ^ 2) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P08AtanDown ^ 2)) = N3.frac (-43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P08AtanH0 = N3.frac (1665321203996885883119876933583352022474461747619794697561016673016658912818906952461599622710048201261455450980057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_03c39a5aa2f8b70f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P08AtanH1 = N3.frac (29369067460756578425762469944555035049005430546329861975158102068084661639252364879582910431) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0051de8f001ed98f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-43575306018312708025 : Int) * (29369067460756578425762469944555035049005430546329861975158102068084661639252364879582910431 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-1279766102074938053790961277458790936198610927114148928739633693685642091222866490432024911731983008502629908775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH1) = N3.frac (-1279766102074938053790961277458790936198610927114148928739633693685642091222866490432024911731983008502629908775) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-1279766102074938053790961277458790936198610927114148928739633693685642091222866490432024911731983008502629908775 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1665321203996885883119876933583352022474461747619794697561016673016658912818906952461599622710048201261455450980057 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH1)) = N3.frac (1665321203996885883119876933583352022474461747619794697561016673016658912818906952461599622710048201261455450980057) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1665321203996885883119876933583352022474461747619794697561016673016658912818906952461599622710048201261455450980057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1665321203996885883119876933583352022474461747619794697561016673016658912818906952461599622710048201261455450980057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P08AtanDown ^ 2)) * q11EdgeS004G001082P08AtanH1)) = q11EdgeS004G001082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P08AtanDown ^ 2) 0 5 q11EdgeS004G001082P08AtanH1 q11EdgeS004G001082P08AtanH0 q11EdgeS004G001082P08AtanH1_exact hBridge33
theorem q11EdgeS004G001082P08AtanP0_exact : (q11EdgeS004G001082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G001082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f3d9aad26daa15df : q11EdgeS004G001082P08AtanP1 = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P08AtanP1_exact : (q11EdgeS004G001082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G001082P08AtanP1 = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f3d9aad26daa15df
  have hBridge2 : q11EdgeS004G001082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P08AtanDown = N3.frac (6601159445) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6601159445 : Int) * (6601159445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (43575306018312708025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P08AtanDown ^ 2) = (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) := pow_two q11EdgeS004G001082P08AtanDown
  have hBridge10 : (q11EdgeS004G001082P08AtanDown ^ 2) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (43575306018312708025 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (43575306018312708025 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P08AtanP0 * (q11EdgeS004G001082P08AtanDown ^ 2)) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43575306018312708025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (43575306018312708025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P08AtanP0 * (q11EdgeS004G001082P08AtanDown ^ 2)) = q11EdgeS004G001082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P08AtanDown ^ 2) 0 q11EdgeS004G001082P08AtanP0 q11EdgeS004G001082P08AtanP1 q11EdgeS004G001082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b04e6c675aae7a23 : q11EdgeS004G001082P08AtanP2 = N3.frac (1898807294589599712091416575208899400625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P08AtanP2_exact : (q11EdgeS004G001082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G001082P08AtanP2 = N3.frac (1898807294589599712091416575208899400625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b04e6c675aae7a23
  have hBridge2 : q11EdgeS004G001082P08AtanP1 = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f3d9aad26daa15df
  have hBridge3 : q11EdgeS004G001082P08AtanDown = N3.frac (6601159445) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6601159445 : Int) * (6601159445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (43575306018312708025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P08AtanDown ^ 2) = (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) := pow_two q11EdgeS004G001082P08AtanDown
  have hBridge10 : (q11EdgeS004G001082P08AtanDown ^ 2) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43575306018312708025 : Int) * (43575306018312708025 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1898807294589599712091416575208899400625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P08AtanP1 * (q11EdgeS004G001082P08AtanDown ^ 2)) = N3.frac (1898807294589599712091416575208899400625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1898807294589599712091416575208899400625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1898807294589599712091416575208899400625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P08AtanP1 * (q11EdgeS004G001082P08AtanDown ^ 2)) = q11EdgeS004G001082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P08AtanDown ^ 2) 1 q11EdgeS004G001082P08AtanP1 q11EdgeS004G001082P08AtanP2 q11EdgeS004G001082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d18e5b255608c9fe : q11EdgeS004G001082P08AtanP3 = N3.frac (82741108931546255453454878967353979155896994355243127515625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P08AtanP3_exact : (q11EdgeS004G001082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G001082P08AtanP3 = N3.frac (82741108931546255453454878967353979155896994355243127515625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d18e5b255608c9fe
  have hBridge2 : q11EdgeS004G001082P08AtanP2 = N3.frac (1898807294589599712091416575208899400625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b04e6c675aae7a23
  have hBridge3 : q11EdgeS004G001082P08AtanDown = N3.frac (6601159445) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6601159445 : Int) * (6601159445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (43575306018312708025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P08AtanDown ^ 2) = (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) := pow_two q11EdgeS004G001082P08AtanDown
  have hBridge10 : (q11EdgeS004G001082P08AtanDown ^ 2) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1898807294589599712091416575208899400625 : Int) * (43575306018312708025 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (82741108931546255453454878967353979155896994355243127515625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P08AtanP2 * (q11EdgeS004G001082P08AtanDown ^ 2)) = N3.frac (82741108931546255453454878967353979155896994355243127515625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82741108931546255453454878967353979155896994355243127515625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (82741108931546255453454878967353979155896994355243127515625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P08AtanP2 * (q11EdgeS004G001082P08AtanDown ^ 2)) = q11EdgeS004G001082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P08AtanDown ^ 2) 2 q11EdgeS004G001082P08AtanP2 q11EdgeS004G001082P08AtanP3 q11EdgeS004G001082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_889ede3ff13909dd : q11EdgeS004G001082P08AtanP4 = N3.frac (3605469141986674904066591396096596828076700160613869600493019678331484250390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P08AtanP4_exact : (q11EdgeS004G001082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G001082P08AtanP4 = N3.frac (3605469141986674904066591396096596828076700160613869600493019678331484250390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_889ede3ff13909dd
  have hBridge2 : q11EdgeS004G001082P08AtanP3 = N3.frac (82741108931546255453454878967353979155896994355243127515625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d18e5b255608c9fe
  have hBridge3 : q11EdgeS004G001082P08AtanDown = N3.frac (6601159445) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6601159445 : Int) * (6601159445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (43575306018312708025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P08AtanDown ^ 2) = (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) := pow_two q11EdgeS004G001082P08AtanDown
  have hBridge10 : (q11EdgeS004G001082P08AtanDown ^ 2) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82741108931546255453454878967353979155896994355243127515625 : Int) * (43575306018312708025 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (3605469141986674904066591396096596828076700160613869600493019678331484250390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P08AtanP3 * (q11EdgeS004G001082P08AtanDown ^ 2)) = N3.frac (3605469141986674904066591396096596828076700160613869600493019678331484250390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3605469141986674904066591396096596828076700160613869600493019678331484250390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (3605469141986674904066591396096596828076700160613869600493019678331484250390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P08AtanP3 * (q11EdgeS004G001082P08AtanDown ^ 2)) = q11EdgeS004G001082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P08AtanDown ^ 2) 3 q11EdgeS004G001082P08AtanP3 q11EdgeS004G001082P08AtanP4 q11EdgeS004G001082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d6fda59a37864c91 : q11EdgeS004G001082P08AtanP5 = N3.frac (157109421201652710557571610420642785735765703377708248032373482106568061064815994148539507822265625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P08AtanP5_exact : (q11EdgeS004G001082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G001082P08AtanP5 = N3.frac (157109421201652710557571610420642785735765703377708248032373482106568061064815994148539507822265625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d6fda59a37864c91
  have hBridge2 : q11EdgeS004G001082P08AtanP4 = N3.frac (3605469141986674904066591396096596828076700160613869600493019678331484250390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_889ede3ff13909dd
  have hBridge3 : q11EdgeS004G001082P08AtanDown = N3.frac (6601159445) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6601159445 : Int) * (6601159445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (43575306018312708025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P08AtanDown ^ 2) = (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) := pow_two q11EdgeS004G001082P08AtanDown
  have hBridge10 : (q11EdgeS004G001082P08AtanDown ^ 2) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3605469141986674904066591396096596828076700160613869600493019678331484250390625 : Int) * (43575306018312708025 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (157109421201652710557571610420642785735765703377708248032373482106568061064815994148539507822265625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P08AtanP4 * (q11EdgeS004G001082P08AtanDown ^ 2)) = N3.frac (157109421201652710557571610420642785735765703377708248032373482106568061064815994148539507822265625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157109421201652710557571610420642785735765703377708248032373482106568061064815994148539507822265625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (157109421201652710557571610420642785735765703377708248032373482106568061064815994148539507822265625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P08AtanP4 * (q11EdgeS004G001082P08AtanDown ^ 2)) = q11EdgeS004G001082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P08AtanDown ^ 2) 4 q11EdgeS004G001082P08AtanP4 q11EdgeS004G001082P08AtanP5 q11EdgeS004G001082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8d91110fee2a74e3 : q11EdgeS004G001082P08AtanP6 = N3.frac (6846091107222003526718224276882941959790704436990582612499299828930364196296185615787164407636930709582603984619140625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P08AtanP6_exact : (q11EdgeS004G001082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G001082P08AtanP6 = N3.frac (6846091107222003526718224276882941959790704436990582612499299828930364196296185615787164407636930709582603984619140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8d91110fee2a74e3
  have hBridge2 : q11EdgeS004G001082P08AtanP5 = N3.frac (157109421201652710557571610420642785735765703377708248032373482106568061064815994148539507822265625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d6fda59a37864c91
  have hBridge3 : q11EdgeS004G001082P08AtanDown = N3.frac (6601159445) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6601159445 : Int) * (6601159445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (43575306018312708025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P08AtanDown ^ 2) = (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanDown) := pow_two q11EdgeS004G001082P08AtanDown
  have hBridge10 : (q11EdgeS004G001082P08AtanDown ^ 2) = N3.frac (43575306018312708025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157109421201652710557571610420642785735765703377708248032373482106568061064815994148539507822265625 : Int) * (43575306018312708025 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (6846091107222003526718224276882941959790704436990582612499299828930364196296185615787164407636930709582603984619140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P08AtanP5 * (q11EdgeS004G001082P08AtanDown ^ 2)) = N3.frac (6846091107222003526718224276882941959790704436990582612499299828930364196296185615787164407636930709582603984619140625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6846091107222003526718224276882941959790704436990582612499299828930364196296185615787164407636930709582603984619140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (6846091107222003526718224276882941959790704436990582612499299828930364196296185615787164407636930709582603984619140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P08AtanP5 * (q11EdgeS004G001082P08AtanDown ^ 2)) = q11EdgeS004G001082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P08AtanDown ^ 2) 5 q11EdgeS004G001082P08AtanP5 q11EdgeS004G001082P08AtanP6 q11EdgeS004G001082P08AtanP5_exact hBridge19
def q11EdgeS004G001082P08AtanSeries : QI := ⟨((2699487160109091946477151550479298234485504085296248513659916033750550129858739634901299296168904685584458727455772089069387382975551316491618530455 : Rat) / (9009 * 2 ^ 481)), ((2699487160160248962763293062474423615073843559454951345722693692892301370702062200126671257219435344091465414447099119123885419060037882020014541673 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS004G001082P08AtanShifted : QI := ⟨((13722697603814630525194548566615496141604967959752983291826469472719999953774228151758529737306932135700877159720966919749274046734649020822852445669282699380651651 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2744539520767804818297880849165872563645602689721775485895177841961858943376258179878292662114457372446031599008509659393013511980733369195596012590791413106554137 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS004G001082P08AtanPositive : QI := ⟨((5681518883110790501530781120007753732798317606841207993152868414785695183614141220872102898820932340635018259728679071930910205541289736582576516645758529234193127 : Rat) / (859165191650390625 * 2 ^ 481)), ((28407594415578346074082866163828463768942750938696121016181597049795259032513724209779936476388662996437083151967005198174908448605915956966636007383425451970398589 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G001082P08AtanValue : QI := ⟨((1164554165041 : Rat) / 1099511627776), ((1164554165043 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4cf4ff3d61fba112 : q11EdgeS004G001082P08AtanSeries.lo = N3.frac (2699487160109091946477151550479298234485504085296248513659916033750550129858739634901299296168904685584458727455772089069387382975551316491618530455) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb7dc16a3082f380 : q11EdgeS004G001082P08AtanSeries.hi = N3.frac (2699487160160248962763293062474423615073843559454951345722693692892301370702062200126671257219435344091465414447099119123885419060037882020014541673) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P08AtanSeries_exact : atser q11EdgeS004G001082P08AtanRatio = q11EdgeS004G001082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082P08AtanRatio q11EdgeS004G001082P08AtanDown q11EdgeS004G001082P08AtanUp q11EdgeS004G001082P08AtanH0 q11EdgeS004G001082P08AtanP6 q11EdgeS004G001082P08AtanSeries
    q11EdgeS004G001082P08AtanDown_exact q11EdgeS004G001082P08AtanUp_exact q11EdgeS004G001082P08AtanH0_exact q11EdgeS004G001082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P08AtanDown = N3.frac (6601159445) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G001082P08AtanUp = N3.frac (52809275561) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G001082P08AtanH0 = N3.frac (1665321203996885883119876933583352022474461747619794697561016673016658912818906952461599622710048201261455450980057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_03c39a5aa2f8b70f
  have hBridge7 : q11EdgeS004G001082P08AtanP6 = N3.frac (6846091107222003526718224276882941959790704436990582612499299828930364196296185615787164407636930709582603984619140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8d91110fee2a74e3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (6601159445 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6601159445 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G001082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (6601159445 : Int) * (1665321203996885883119876933583352022474461747619794697561016673016658912818906952461599622710048201261455450980057 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (10993050794722814997943941687361381897917145436591614036765823674886394624697959203818054349260871180162317564683737772188365 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanH0) = N3.frac (10993050794722814997943941687361381897917145436591614036765823674886394624697959203818054349260871180162317564683737772188365) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6601159445 : Int) * (6846091107222003526718224276882941959790704436990582612499299828930364196296185615787164407636930709582603984619140625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (45192138973769036292219316038974127477259218817443791788552528121630557861670399695126581439240355284371758300763274864501953125 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanP6) = N3.frac (45192138973769036292219316038974127477259218817443791788552528121630557861670399695126581439240355284371758300763274864501953125) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (45192138973769036292219316038974127477259218817443791788552528121630557861670399695126581439240355284371758300763274864501953125 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (45192138973769036292219316038974127477259218817443791788552528121630557861670399695126581439240355284371758300763274864501953125 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanP6) / (13 : Rat)) = N3.frac (45192138973769036292219316038974127477259218817443791788552528121630557861670399695126581439240355284371758300763274864501953125) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((10993050794722814997943941687361381897917145436591614036765823674886394624697959203818054349260871180162317564683737772188365 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (45192138973769036292219316038974127477259218817443791788552528121630557861670399695126581439240355284371758300763274864501953125 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2699487160109091946477151550479298234485504085296248513659916033750550129858739634901299296168904685584458727455772089069387382975551316491618530455 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanH0) - ((q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanP6) / (13 : Rat))) = N3.frac (2699487160109091946477151550479298234485504085296248513659916033750550129858739634901299296168904685584458727455772089069387382975551316491618530455) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((10993050794722814997943941687361381897917145436591614036765823674886394624697959203818054349260871180162317564683737772188365 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (45192138973769036292219316038974127477259218817443791788552528121630557861670399695126581439240355284371758300763274864501953125 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2699487160109092009113456168123182535501476115314389197141193314727645548792543611481252492444078663029900602242904513208644387833450278691325561705 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanH0) + ((q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanP6) / (13 : Rat))) = N3.frac (2699487160109092009113456168123182535501476115314389197141193314727645548792543611481252492444078663029900602242904513208644387833450278691325561705) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52809275561 : Int) * 137438953472 - (6601159445 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G001082P08AtanUp - q11EdgeS004G001082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2699487160109092009113456168123182535501476115314389197141193314727645548792543611481252492444078663029900602242904513208644387833450278691325561705 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2699487160160248962763293062474423615073843559454951345722693692892301370702062200126671257219435344091465414447099119123885419060037882020014541673 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanH0) + ((q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P08AtanUp - q11EdgeS004G001082P08AtanDown)) = N3.frac (2699487160160248962763293062474423615073843559454951345722693692892301370702062200126671257219435344091465414447099119123885419060037882020014541673) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G001082P08AtanSeries.lo = N3.frac (2699487160109091946477151550479298234485504085296248513659916033750550129858739634901299296168904685584458727455772089069387382975551316491618530455) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4cf4ff3d61fba112
  have hBridge52 : q11EdgeS004G001082P08AtanSeries.hi = N3.frac (2699487160160248962763293062474423615073843559454951345722693692892301370702062200126671257219435344091465414447099119123885419060037882020014541673) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fb7dc16a3082f380
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2699487160109091946477151550479298234485504085296248513659916033750550129858739634901299296168904685584458727455772089069387382975551316491618530455 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (2699487160109091946477151550479298234485504085296248513659916033750550129858739634901299296168904685584458727455772089069387382975551316491618530455 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanH0) - ((q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanP6) / (13 : Rat))) = q11EdgeS004G001082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2699487160160248962763293062474423615073843559454951345722693692892301370702062200126671257219435344091465414447099119123885419060037882020014541673 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (2699487160160248962763293062474423615073843559454951345722693692892301370702062200126671257219435344091465414447099119123885419060037882020014541673 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanH0) + ((q11EdgeS004G001082P08AtanDown * q11EdgeS004G001082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P08AtanUp - q11EdgeS004G001082P08AtanDown)) = q11EdgeS004G001082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3adc8d4f349a8d14 : q11EdgeS004G001082P08AtanShifted.lo = N3.frac (13722697603814630525194548566615496141604967959752983291826469472719999953774228151758529737306932135700877159720966919749274046734649020822852445669282699380651651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26da26a367e9336d : q11EdgeS004G001082P08AtanShifted.hi = N3.frac (2744539520767804818297880849165872563645602689721775485895177841961858943376258179878292662114457372446031599008509659393013511980733369195596012590791413106554137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P08AtanShifted_exact : atanS q11EdgeS004G001082P08AtanReduced = q11EdgeS004G001082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082P08AtanReduced q11EdgeS004G001082P08AtanRatio q11EdgeS004G001082P08AtanIndex q11EdgeS004G001082P08AtanSeries q11EdgeS004G001082P08AtanShifted
    q11EdgeS004G001082P08AtanIndex_exact q11EdgeS004G001082P08AtanRatio_exact q11EdgeS004G001082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G001082P08AtanSeries.lo = N3.frac (2699487160109091946477151550479298234485504085296248513659916033750550129858739634901299296168904685584458727455772089069387382975551316491618530455) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4cf4ff3d61fba112
  have hBridge9 : q11EdgeS004G001082P08AtanSeries.hi = N3.frac (2699487160160248962763293062474423615073843559454951345722693692892301370702062200126671257219435344091465414447099119123885419060037882020014541673) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fb7dc16a3082f380
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (2699487160109091946477151550479298234485504085296248513659916033750550129858739634901299296168904685584458727455772089069387382975551316491618530455 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (13722697603814630525194548566615496141604967959752983291826469472719999953774228151758529737306932135700877159720966919749274046734649020822852445669282699380651651 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G001082P08AtanSeries.lo) = N3.frac (13722697603814630525194548566615496141604967959752983291826469472719999953774228151758529737306932135700877159720966919749274046734649020822852445669282699380651651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (2699487160160248962763293062474423615073843559454951345722693692892301370702062200126671257219435344091465414447099119123885419060037882020014541673 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (2744539520767804818297880849165872563645602689721775485895177841961858943376258179878292662114457372446031599008509659393013511980733369195596012590791413106554137 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G001082P08AtanSeries.hi) = N3.frac (2744539520767804818297880849165872563645602689721775485895177841961858943376258179878292662114457372446031599008509659393013511980733369195596012590791413106554137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G001082P08AtanShifted.lo = N3.frac (13722697603814630525194548566615496141604967959752983291826469472719999953774228151758529737306932135700877159720966919749274046734649020822852445669282699380651651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3adc8d4f349a8d14
  have hBridge21 : q11EdgeS004G001082P08AtanShifted.hi = N3.frac (2744539520767804818297880849165872563645602689721775485895177841961858943376258179878292662114457372446031599008509659393013511980733369195596012590791413106554137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_26da26a367e9336d
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (13722697603814630525194548566615496141604967959752983291826469472719999953774228151758529737306932135700877159720966919749274046734649020822852445669282699380651651 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (13722697603814630525194548566615496141604967959752983291826469472719999953774228151758529737306932135700877159720966919749274046734649020822852445669282699380651651 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G001082P08AtanSeries.lo) = q11EdgeS004G001082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (2744539520767804818297880849165872563645602689721775485895177841961858943376258179878292662114457372446031599008509659393013511980733369195596012590791413106554137 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2744539520767804818297880849165872563645602689721775485895177841961858943376258179878292662114457372446031599008509659393013511980733369195596012590791413106554137 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G001082P08AtanSeries.hi) = q11EdgeS004G001082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G001082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4b107666e49d1717 : q11EdgeS004G001082P08AtanPositive.lo = N3.frac (5681518883110790501530781120007753732798317606841207993152868414785695183614141220872102898820932340635018259728679071930910205541289736582576516645758529234193127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a58f0d733c2bcd98 : q11EdgeS004G001082P08AtanPositive.hi = N3.frac (28407594415578346074082866163828463768942750938696121016181597049795259032513724209779936476388662996437083151967005198174908448605915956966636007383425451970398589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P08AtanPositive_exact : atanP q11EdgeS004G001082P08AtanMagnitude = q11EdgeS004G001082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082P08AtanMagnitude q11EdgeS004G001082P08AtanReduced q11EdgeS004G001082P08AtanShifted q11EdgeS004G001082P08AtanPositive
    q11EdgeS004G001082P08AtanReduced_exact q11EdgeS004G001082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P08AtanMagnitude = N3.frac (5307671646818550506479) (2980334365950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt7 : (1 : Int) * 2980334365950000000000 < (5307671646818550506479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2327337280868550506478 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G001082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G001082P08AtanShifted.lo = N3.frac (13722697603814630525194548566615496141604967959752983291826469472719999953774228151758529737306932135700877159720966919749274046734649020822852445669282699380651651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3adc8d4f349a8d14
  have hBridge24 : q11EdgeS004G001082P08AtanShifted.hi = N3.frac (2744539520767804818297880849165872563645602689721775485895177841961858943376258179878292662114457372446031599008509659393013511980733369195596012590791413106554137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_26da26a367e9336d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) - (2744539520767804818297880849165872563645602689721775485895177841961858943376258179878292662114457372446031599008509659393013511980733369195596012590791413106554137 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (5681518883110790501530781120007753732798317606841207993152868414785695183614141220872102898820932340635018259728679071930910205541289736582576516645758529234193127 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P08AtanShifted.hi) = N3.frac (5681518883110790501530781120007753732798317606841207993152868414785695183614141220872102898820932340635018259728679071930910205541289736582576516645758529234193127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (13722697603814630525194548566615496141604967959752983291826469472719999953774228151758529737306932135700877159720966919749274046734649020822852445669282699380651651 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (28407594415578346074082866163828463768942750938696121016181597049795259032513724209779936476388662996437083151967005198174908448605915956966636007383425451970398589 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P08AtanShifted.lo) = N3.frac (28407594415578346074082866163828463768942750938696121016181597049795259032513724209779936476388662996437083151967005198174908448605915956966636007383425451970398589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G001082P08AtanPositive.lo = N3.frac (5681518883110790501530781120007753732798317606841207993152868414785695183614141220872102898820932340635018259728679071930910205541289736582576516645758529234193127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4b107666e49d1717
  have hBridge46 : q11EdgeS004G001082P08AtanPositive.hi = N3.frac (28407594415578346074082866163828463768942750938696121016181597049795259032513724209779936476388662996437083151967005198174908448605915956966636007383425451970398589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a58f0d733c2bcd98
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (5681518883110790501530781120007753732798317606841207993152868414785695183614141220872102898820932340635018259728679071930910205541289736582576516645758529234193127 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (5681518883110790501530781120007753732798317606841207993152868414785695183614141220872102898820932340635018259728679071930910205541289736582576516645758529234193127 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P08AtanShifted.hi) = q11EdgeS004G001082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (28407594415578346074082866163828463768942750938696121016181597049795259032513724209779936476388662996437083151967005198174908448605915956966636007383425451970398589 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (28407594415578346074082866163828463768942750938696121016181597049795259032513724209779936476388662996437083151967005198174908448605915956966636007383425451970398589 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P08AtanShifted.lo) = q11EdgeS004G001082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G001082P08AtanValue_exact : atanI q11EdgeS004G001082P08AtanArgument = q11EdgeS004G001082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082P08AtanArgument q11EdgeS004G001082P08AtanMagnitude q11EdgeS004G001082P08AtanPositive q11EdgeS004G001082P08AtanValue
    q11EdgeS004G001082P08AtanMagnitude_exact q11EdgeS004G001082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P08AtanArgument = N3.frac (5307671646818550506479) (2980334365950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt7 : (0 : Int) * 2980334365950000000000 ≤ (5307671646818550506479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5307671646818550506479 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P08AtanPositive.lo = N3.frac (5681518883110790501530781120007753732798317606841207993152868414785695183614141220872102898820932340635018259728679071930910205541289736582576516645758529234193127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4b107666e49d1717
  have hBridge10 : q11EdgeS004G001082P08AtanPositive.hi = N3.frac (28407594415578346074082866163828463768942750938696121016181597049795259032513724209779936476388662996437083151967005198174908448605915956966636007383425451970398589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a58f0d733c2bcd98
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1164554165041 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (5681518883110790501530781120007753732798317606841207993152868414785695183614141220872102898820932340635018259728679071930910205541289736582576516645758529234193127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4284546787345027137241720759383600389224891019806670380779372889969747601683124923036557039394669475453744337149128634419319454396856296583091244523367785721495552 rfl
  have hInt13 : (5681518883110790501530781120007753732798317606841207993152868414785695183614141220872102898820932340635018259728679071930910205541289736582576516645758529234193127 : Int) * 1099511627776 < ((1164554165041 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1079648595688109995882975865983876121488518531292863672658841421489788759062737746271883680686468976728811972068849321525712820401481289309465555476632214278504447 rfl
  have hBridge14 : (rdn q11EdgeS004G001082P08AtanPositive.lo) = N3.frac (1164554165041) 1099511627776 := root129_rdn_cert (1164554165041 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1164554165043 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (28407594415578346074082866163828463768942750938696121016181597049795259032513724209779936476388662996437083151967005198174908448605915956966636007383425451970398589 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21422766953127866980703468849672901492594442333983624149628091582544788892634542214759477873549458596249229383502448558865860444076511068246745258721459158923608063 rfl
  have hInt17 : (28407594415578346074082866163828463768942750938696121016181597049795259032513724209779936476388662996437083151967005198174908448605915956966636007383425451970398589 : Int) * 1099511627776 ≤ (1164554165043 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5398209962037818684920014277164481060972605421514046117562979974752892911094771131782725726856233664663552162587441220859300929915176861216038741278540841076391936 rfl
  have hBridge18 : (rup q11EdgeS004G001082P08AtanPositive.hi) = N3.frac (1164554165043) 1099511627776 := root129_rup_cert (1164554165043 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082P08AtanValue.lo = N3.frac (1164554165041) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G001082P08AtanValue.hi = N3.frac (1164554165043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1164554165041 : Int) * 1099511627776 = (1164554165041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082P08AtanPositive.lo) = q11EdgeS004G001082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1164554165043 : Int) * 1099511627776 = (1164554165043 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082P08AtanPositive.hi) = q11EdgeS004G001082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082P08 : EV := ⟨⟨((-149797856099 : Rat) / 549755813888), ((-74898928047 : Rat) / 274877906944)⟩, ⟨((288494491271 : Rat) / 2199023255552), ((288494491287 : Rat) / 2199023255552)⟩, ⟨((1164554165041 : Rat) / 1099511627776), ((1164554165043 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G001082P08AtU_exact : edge q11EdgeS004G001082P08U q11EdgeS004G001082Y = q11EdgeS004G001082P08 := by
  refine q11Edge082_exact q11EdgeS004G001082P08U q11EdgeS004G001082Y q11EdgeS004G001082P08LogArgument q11EdgeS004G001082P08AtanArgument q11EdgeS004G001082P08LogValue q11EdgeS004G001082P08AtanValue q11EdgeS004G001082P08
    q11EdgeS004G001082P08LogArgument_exact q11EdgeS004G001082P08AtanArgument_exact q11EdgeS004G001082P08LogValue_exact q11EdgeS004G001082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P08U = N3.frac (5307671646818550506479) (5338757572619232605000) := rfl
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
  have hInt18 : (0 : Int) * 5338757572619232605000 ≤ (5307671646818550506479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5307671646818550506479 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082P08LogValue.lo = N3.frac (288494491271) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G001082P08LogValue.hi = N3.frac (288494491287) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (288494491271 : Int) * (2199023255552 : Int) = (288494491271 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P08LogValue.lo) = N3.frac (288494491271) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (288494491287 : Int) * (2199023255552 : Int) = (288494491287 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P08LogValue.hi) = N3.frac (288494491287) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082P08AtanValue.lo = N3.frac (1164554165041) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G001082P08AtanValue.hi = N3.frac (1164554165043) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((288494491271 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1910528764281 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1910528764281) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5307671646818550506479 : Int) * (-1910528764281 : Int) * (11740052057944037938735045672960000 : Int) = (-10140459352605545564170910554276599 : Int) * 5338757572619232605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10140459352605545564170910554276599) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (1164554165041 : Int) * (9171915670268779639636754432 : Int) = (5423063748565469360553046875 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082P08AtanValue.lo) = N3.frac (5423063748565469360553046875) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10140459352605545564170910554276599 : Int) * 9171915670268779639636754432 + (5423063748565469360553046875 : Int) * 11740052057944037938735045672960000) * (11740052057944037938735045672960000 : Int) = (-3198937754441744782663010554276599 : Int) * 11740052057944037938735045672960000 * 9171915670268779639636754432 := rfl
  have hBridge57 : ((q11EdgeS004G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P08AtanValue.lo)) = N3.frac (-3198937754441744782663010554276599) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((288494491287 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1910528764265 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1910528764265) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2348010411588807587747009134592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5307671646818550506479 : Int) * (-1910528764265 : Int) * (2348010411588807587747009134592000 : Int) = (-2028091870504124563564362749234587 : Int) * 5338757572619232605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2028091870504124563564362749234587) (2348010411588807587747009134592000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (223705260250458039991140352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (1164554165043 : Int) * (223705260250458039991140352 : Int) = (132269847526214217206015625 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082P08AtanValue.hi) = N3.frac (132269847526214217206015625) (223705260250458039991140352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2348010411588807587747009134592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (223705260250458039991140352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2348010411588807587747009134592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2028091870504124563564362749234587 : Int) * 223705260250458039991140352 + (132269847526214217206015625 : Int) * 2348010411588807587747009134592000) * (2348010411588807587747009134592000 : Int) = (-639787550868980139770022749234587 : Int) * 2348010411588807587747009134592000 * 223705260250458039991140352 := rfl
  have hBridge77 : ((q11EdgeS004G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P08AtanValue.hi)) = N3.frac (-639787550868980139770022749234587) (2348010411588807587747009134592000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11740052057944037938735045672960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-299595712198 : Int) * 11740052057944037938735045672960000 ≤ (-3198937754441744782663010554276599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 994629731895821015178026130866176 rfl
  have hInt80 : (-3198937754441744782663010554276599 : Int) * 1099511627776 < ((-299595712198 : Int)+1) * 11740052057944037938735045672960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10745422326048216923557019542093823 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P08AtanValue.lo))) = N3.frac (-299595712198) 1099511627776 := root129_rdn_cert (-299595712198 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2348010411588807587747009134592000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-299595712188 : Int)-1) * 2348010411588807587747009134592000 < (-639787550868980139770022749234587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363071488798604333307385492799487 rfl
  have hInt84 : (-639787550868980139770022749234587 : Int) * 1099511627776 ≤ (-299595712188 : Int) * 2348010411588807587747009134592000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1984938922790203254439623641792512 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P08AtanValue.hi))) = N3.frac (-299595712188) 1099511627776 := root129_rup_cert (-299595712188 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082P08.g.lo = N3.frac (-149797856099) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-299595712198 : Int) * 549755813888 = (-149797856099 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P08AtanValue.lo))) = q11EdgeS004G001082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082P08.g.hi = N3.frac (-74898928047) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-299595712188 : Int) * 274877906944 = (-74898928047 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P08AtanValue.hi))) = q11EdgeS004G001082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082P08.l.lo = N3.frac (288494491271) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (288494491271 : Int) * 2199023255552 = (288494491271 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P08LogValue.lo) = q11EdgeS004G001082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082P08.l.hi = N3.frac (288494491287) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (288494491287 : Int) * 2199023255552 = (288494491287 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P08LogValue.hi) = q11EdgeS004G001082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082P08.a.lo = N3.frac (1164554165041) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1164554165041 : Int) * 1099511627776 = (1164554165041 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G001082P08AtanValue.lo = q11EdgeS004G001082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082P08.a.hi = N3.frac (1164554165043) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1164554165043 : Int) * 1099511627776 = (1164554165043 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G001082P08AtanValue.hi = q11EdgeS004G001082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082P08_exact : edge (q11EdgeS004G001082X - pinnedEdge 8) q11EdgeS004G001082Y = q11EdgeS004G001082P08 := by
  rw [q11EdgeS004G001082P08U_exact]
  exact q11EdgeS004G001082P08AtU_exact

end Li2Lean.P0.Q11Data
end
