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
def q11EdgeS004G001082P06U : Rat := ((6642361039973358657729 : Rat) / 5338757572619232605000)
def q11EdgeS004G001082P06LogArgument : Rat := ((53003353118218547291494818717438000571437441 : Rat) / 28502332419199200701929519139095086025000000)
def q11EdgeS004G001082P06AtanArgument : Rat := ((2214120346657786219243 : Rat) / 993444788650000000000)
theorem q11EdgeS004G001082P06U_exact : q11EdgeS004G001082X - pinnedEdge 6 = q11EdgeS004G001082P06U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11981118612592591262729 : Int) * 32 - (32 : Int) * 5338757572619232605000) * (5338757572619232605000 : Int) = (6642361039973358657729 : Int) * 5338757572619232605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G001082X - pinnedEdge 6) = N3.frac (6642361039973358657729) (5338757572619232605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082P06U = N3.frac (6642361039973358657729) (5338757572619232605000) := rfl
  have hInt9 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6642361039973358657729 : Int) * 5338757572619232605000 = (6642361039973358657729 : Int) * 5338757572619232605000 := rfl
  have hBridge12 : (q11EdgeS004G001082X - pinnedEdge 6) = q11EdgeS004G001082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G001082P06LogArgument_exact : q11EdgeS004G001082P06U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082P06LogArgument := by
  have hBridge1 : q11EdgeS004G001082P06U = N3.frac (6642361039973358657729) (5338757572619232605000) := rfl
  have hInt2 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6642361039973358657729 : Int) * (6642361039973358657729 : Int) * (28502332419199200701929519139095086025000000 : Int) = (44120960185355958772092318717438000571437441 : Int) * 5338757572619232605000 * 5338757572619232605000 := rfl
  have hBridge6 : (q11EdgeS004G001082P06U * q11EdgeS004G001082P06U) = N3.frac (44120960185355958772092318717438000571437441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P06U ^ 2) = (q11EdgeS004G001082P06U * q11EdgeS004G001082P06U) := pow_two q11EdgeS004G001082P06U
  have hBridge8 : (q11EdgeS004G001082P06U ^ 2) = N3.frac (44120960185355958772092318717438000571437441) (28502332419199200701929519139095086025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((44120960185355958772092318717438000571437441 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 28502332419199200701929519139095086025000000) * (28502332419199200701929519139095086025000000 : Int) = (53003353118218547291494818717438000571437441 : Int) * 28502332419199200701929519139095086025000000 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082P06U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (53003353118218547291494818717438000571437441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082P06LogArgument = N3.frac (53003353118218547291494818717438000571437441) (28502332419199200701929519139095086025000000) := rfl
  have hInt23 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53003353118218547291494818717438000571437441 : Int) * 28502332419199200701929519139095086025000000 = (53003353118218547291494818717438000571437441 : Int) * 28502332419199200701929519139095086025000000 := rfl
  have hBridge26 : ((q11EdgeS004G001082P06U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082P06AtanArgument_exact : q11EdgeS004G001082P06U / q11EdgeS004G001082Y = q11EdgeS004G001082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G001082P06U = N3.frac (6642361039973358657729) (5338757572619232605000) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6642361039973358657729 : Int) * 1067751514523846521 * (993444788650000000000 : Int) = (2214120346657786219243 : Int) * 5338757572619232605000 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082P06U / q11EdgeS004G001082Y) = N3.frac (2214120346657786219243) (993444788650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082P06AtanArgument = N3.frac (2214120346657786219243) (993444788650000000000) := rfl
  have hInt10 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2214120346657786219243 : Int) * 993444788650000000000 = (2214120346657786219243 : Int) * 993444788650000000000 := rfl
  have hBridge13 : (q11EdgeS004G001082P06U / q11EdgeS004G001082Y) = q11EdgeS004G001082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082P06LogK : Int := 1
def q11EdgeS004G001082P06LogDown : Rat := ((1022333930561 : Rat) / 1099511627776)
def q11EdgeS004G001082P06LogUp : Rat := ((511166965281 : Rat) / 549755813888)
def q11EdgeS004G001082P06LogY : Rat := ((-77177697215 : Rat) / 2121845558337)
theorem q11EdgeS004G001082P06LogK_exact : logRed q11EdgeS004G001082P06LogArgument = q11EdgeS004G001082P06LogK := by
  have hBridge1 : q11EdgeS004G001082P06LogArgument = N3.frac (53003353118218547291494818717438000571437441) (28502332419199200701929519139095086025000000) := rfl
  have hInt2 : (28502332419199200701929519139095086025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8508577084895471867805879000913179844092161 : Int) * 53003353118218547291494818717438000571437441 + (-15822674058089175576468300304438554223122218 : Int) * 28502332419199200701929519139095086025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082P06LogArgument.num = (53003353118218547291494818717438000571437441 : Int) ∧ q11EdgeS004G001082P06LogArgument.den = (28502332419199200701929519139095086025000000 : Nat) := N3.canonical hInt2 (8508577084895471867805879000913179844092161) (-15822674058089175576468300304438554223122218) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 53003353118218547291494818717438000571437441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (53003353118218547291494818717438000571437441 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 53003353118218547291494818717438000571437441 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28502332419199200701929519139095086025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28502332419199200701929519139095086025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28502332419199200701929519139095086025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (57004664838398401403859038278190172050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53003353118218547291494818717438000571437441 : Int) * 1 * (57004664838398401403859038278190172050000000 : Int) = (53003353118218547291494818717438000571437441 : Int) * 28502332419199200701929519139095086025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G001082P06LogArgument / pow2z (1 : Int)) = N3.frac (53003353118218547291494818717438000571437441) (57004664838398401403859038278190172050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (57004664838398401403859038278190172050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57004664838398401403859038278190172049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (53003353118218547291494818717438000571437441 : Int) * 3 ≤ (4 : Int) * 57004664838398401403859038278190172050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69008599998937963740951696960446686485687677 rfl
  have hBridge42 : (q11EdgeS004G001082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (57004664838398401403859038278190172050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57004664838398401403859038278190172049999999 rfl
  have hInt45 : (2 : Int) * 57004664838398401403859038278190172050000000 ≤ (53003353118218547291494818717438000571437441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45000729677858839066766379595933657614312323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G001082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G001082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 53003353118218547291494818717438000571437441 : Int) - (Nat.log2 28502332419199200701929519139095086025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G001082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G001082P06LogDown_exact : rdn (q11EdgeS004G001082P06LogArgument / pow2z q11EdgeS004G001082P06LogK) = q11EdgeS004G001082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G001082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P06LogArgument = N3.frac (53003353118218547291494818717438000571437441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57004664838398401403859038278190172050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53003353118218547291494818717438000571437441 : Int) * 1 * (57004664838398401403859038278190172050000000 : Int) = (53003353118218547291494818717438000571437441 : Int) * 28502332419199200701929519139095086025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P06LogArgument / pow2z q11EdgeS004G001082P06LogK) = N3.frac (53003353118218547291494818717438000571437441) (57004664838398401403859038278190172050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (57004664838398401403859038278190172050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1022333930561 : Int) * 57004664838398401403859038278190172050000000 ≤ (53003353118218547291494818717438000571437441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46330706519273131752776251342655906011961216 rfl
  have hInt18 : (53003353118218547291494818717438000571437441 : Int) * 1099511627776 < ((1022333930561 : Int)+1) * 57004664838398401403859038278190172050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10673958319125269651082786935534266038038783 rfl
  have hBridge19 : (rdn (q11EdgeS004G001082P06LogArgument / pow2z q11EdgeS004G001082P06LogK)) = N3.frac (1022333930561) 1099511627776 := root129_rdn_cert (1022333930561 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P06LogDown = N3.frac (1022333930561) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1022333930561 : Int) * 1099511627776 = (1022333930561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G001082P06LogArgument / pow2z q11EdgeS004G001082P06LogK)) = q11EdgeS004G001082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P06LogUp_exact : rup (q11EdgeS004G001082P06LogArgument / pow2z q11EdgeS004G001082P06LogK) = q11EdgeS004G001082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G001082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P06LogArgument = N3.frac (53003353118218547291494818717438000571437441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57004664838398401403859038278190172050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53003353118218547291494818717438000571437441 : Int) * 1 * (57004664838398401403859038278190172050000000 : Int) = (53003353118218547291494818717438000571437441 : Int) * 28502332419199200701929519139095086025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P06LogArgument / pow2z q11EdgeS004G001082P06LogK) = N3.frac (53003353118218547291494818717438000571437441) (57004664838398401403859038278190172050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (57004664838398401403859038278190172050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1022333930562 : Int)-1) * 57004664838398401403859038278190172050000000 < (53003353118218547291494818717438000571437441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46330706519273131752776251342655906011961215 rfl
  have hInt18 : (53003353118218547291494818717438000571437441 : Int) * 1099511627776 ≤ (1022333930562 : Int) * 57004664838398401403859038278190172050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10673958319125269651082786935534266038038784 rfl
  have hBridge19 : (rup (q11EdgeS004G001082P06LogArgument / pow2z q11EdgeS004G001082P06LogK)) = N3.frac (1022333930562) 1099511627776 := root129_rup_cert (1022333930562 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P06LogUp = N3.frac (511166965281) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1022333930562 : Int) * 549755813888 = (511166965281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G001082P06LogArgument / pow2z q11EdgeS004G001082P06LogK)) = q11EdgeS004G001082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P06LogY_exact : logCoordinate q11EdgeS004G001082P06LogDown = q11EdgeS004G001082P06LogY := by
  have hBridge1 : q11EdgeS004G001082P06LogDown = N3.frac (1022333930561) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1022333930561 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-77177697215 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082P06LogDown - (1 : Rat)) = N3.frac (-77177697215) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1022333930561 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2121845558337 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082P06LogDown + (1 : Rat)) = N3.frac (2121845558337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-77177697215 : Int) * 1099511627776 * (2121845558337 : Int) = (-77177697215 : Int) * 1099511627776 * (2121845558337 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082P06LogDown - (1 : Rat)) / (q11EdgeS004G001082P06LogDown + (1 : Rat))) = N3.frac (-77177697215) (2121845558337) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082P06LogDown = ((q11EdgeS004G001082P06LogDown - (1 : Rat)) / (q11EdgeS004G001082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082P06LogDown = N3.frac (-77177697215) (2121845558337) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082P06LogY = N3.frac (-77177697215) (2121845558337) := rfl
  have hInt23 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-77177697215 : Int) * 2121845558337 = (-77177697215 : Int) * 2121845558337 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082P06LogDown = q11EdgeS004G001082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082P06LogH0 : Rat := ((142501703742325537044848819494963987885132640947513570143959227351224089277900518233715748867489555172719612080791826547285148 : Rat) / 142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373)
def q11EdgeS004G001082P06LogH1 : Rat := ((10554181516523681084676027589661246618335406934689237816970634058524599364439190790022103748778603599 : Rat) / 31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317)
def q11EdgeS004G001082P06LogH2 : Rat := ((7033702222864646095082424183052778907331327924271895867804263182850963305568 : Rat) / 35135274364765735941619372643472935187761185917902027338629396939367160478465)
def q11EdgeS004G001082P06LogH3 : Rat := ((223200366603810962387955758802548202387600330518071 : Rat) / 1560794783813623064753865900069871033754642933259597)
def q11EdgeS004G001082P06LogH4 : Rat := ((5508680208922855549007476 : Rat) / 49524514307779007972261259)
def q11EdgeS004G001082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P06LogP1 : Rat := ((5956396947410218756225 : Rat) / 4502228573434455270205569)
def q11EdgeS004G001082P06LogP2 : Rat := ((35478664595117772303529733918108785976250625 : Rat) / 20270062127449650191608648052855467970839518613761)
def q11EdgeS004G001082P06LogP3 : Rat := ((211325009492550503716918820195292241428007419444264128776378890625 : Rat) / 91260452895495418030180188684345286201977106280265006074362069972382235009)
def q11EdgeS004G001082P06LogP4 : Rat := ((1258735641452863322136037798895832328524377508350152914789735981451026301546532812890625 : Rat) / 410875418650668638767851685498529524948958264284626270742076934823601029556431464973191191098565121)
def q11EdgeS004G001082P06LogP5 : Rat := ((7497529132346278705632244207991302588759138221955733559704498827344545594255439105307221479387017834462890625 : Rat) / 1849855049970884442046339900350708149455403496547648415604153754062143742950921258601520311952172528580824979219578603358849)
def q11EdgeS004G001082P06LogP6 : Rat := ((44658259637026560504470804971869489863495779777186536091682858045229602782215648738209615251594011652414060035010181808105712890625 : Rat) / 8328470262690938028638431034604437649047736062138971955318150590671976746636717566840240688960085829351370633353379216759061761754158203098105230081)
theorem q11EdgeS004G001082P06LogH6_exact : hsum (q11EdgeS004G001082P06LogY ^ 2) 6 0 = q11EdgeS004G001082P06LogH6 := by
  have hBridge1 : q11EdgeS004G001082P06LogY = N3.frac (-77177697215) (2121845558337) := rfl
  have hInt2 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77177697215 : Int) * (-77177697215 : Int) * (4502228573434455270205569 : Int) = (5956396947410218756225 : Int) * 2121845558337 * 2121845558337 := rfl
  have hBridge6 : (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) = N3.frac (5956396947410218756225) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P06LogY ^ 2) = (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) := pow_two q11EdgeS004G001082P06LogY
  have hBridge8 : (q11EdgeS004G001082P06LogY ^ 2) = N3.frac (5956396947410218756225) (4502228573434455270205569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082P06LogH5_exact : hsum (q11EdgeS004G001082P06LogY ^ 2) 5 1 = q11EdgeS004G001082P06LogH5 := by
  have hBridge1 : q11EdgeS004G001082P06LogY = N3.frac (-77177697215) (2121845558337) := rfl
  have hInt2 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77177697215 : Int) * (-77177697215 : Int) * (4502228573434455270205569 : Int) = (5956396947410218756225 : Int) * 2121845558337 * 2121845558337 := rfl
  have hBridge6 : (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) = N3.frac (5956396947410218756225) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P06LogY ^ 2) = (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) := pow_two q11EdgeS004G001082P06LogY
  have hBridge8 : (q11EdgeS004G001082P06LogY ^ 2) = N3.frac (5956396947410218756225) (4502228573434455270205569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5956396947410218756225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4502228573434455270205569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH6)) = q11EdgeS004G001082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P06LogY ^ 2) 5 0 q11EdgeS004G001082P06LogH6 q11EdgeS004G001082P06LogH5 q11EdgeS004G001082P06LogH6_exact hBridge32
theorem q11EdgeS004G001082P06LogH4_exact : hsum (q11EdgeS004G001082P06LogY ^ 2) 4 2 = q11EdgeS004G001082P06LogH4 := by
  have hBridge1 : q11EdgeS004G001082P06LogY = N3.frac (-77177697215) (2121845558337) := rfl
  have hInt2 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77177697215 : Int) * (-77177697215 : Int) * (4502228573434455270205569 : Int) = (5956396947410218756225 : Int) * 2121845558337 * 2121845558337 := rfl
  have hBridge6 : (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) = N3.frac (5956396947410218756225) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P06LogY ^ 2) = (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) := pow_two q11EdgeS004G001082P06LogY
  have hBridge8 : (q11EdgeS004G001082P06LogY ^ 2) = N3.frac (5956396947410218756225) (4502228573434455270205569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P06LogH4 = N3.frac (5508680208922855549007476) (49524514307779007972261259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49524514307779007972261259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5956396947410218756225 : Int) * (1 : Int) * (49524514307779007972261259 : Int) = (5956396947410218756225 : Int) * 4502228573434455270205569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH5) = N3.frac (5956396947410218756225) (49524514307779007972261259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49524514307779007972261259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49524514307779007972261259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49524514307779007972261259 + (5956396947410218756225 : Int) * 9) * (49524514307779007972261259 : Int) = (5508680208922855549007476 : Int) * 9 * 49524514307779007972261259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH5)) = N3.frac (5508680208922855549007476) (49524514307779007972261259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49524514307779007972261259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49524514307779007972261259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5508680208922855549007476 : Int) * 49524514307779007972261259 = (5508680208922855549007476 : Int) * 49524514307779007972261259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH5)) = q11EdgeS004G001082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P06LogY ^ 2) 4 1 q11EdgeS004G001082P06LogH5 q11EdgeS004G001082P06LogH4 q11EdgeS004G001082P06LogH5_exact hBridge32
theorem q11EdgeS004G001082P06LogH3_exact : hsum (q11EdgeS004G001082P06LogY ^ 2) 3 3 = q11EdgeS004G001082P06LogH3 := by
  have hBridge1 : q11EdgeS004G001082P06LogY = N3.frac (-77177697215) (2121845558337) := rfl
  have hInt2 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77177697215 : Int) * (-77177697215 : Int) * (4502228573434455270205569 : Int) = (5956396947410218756225 : Int) * 2121845558337 * 2121845558337 := rfl
  have hBridge6 : (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) = N3.frac (5956396947410218756225) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P06LogY ^ 2) = (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) := pow_two q11EdgeS004G001082P06LogY
  have hBridge8 : (q11EdgeS004G001082P06LogY ^ 2) = N3.frac (5956396947410218756225) (4502228573434455270205569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P06LogH3 = N3.frac (223200366603810962387955758802548202387600330518071) (1560794783813623064753865900069871033754642933259597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P06LogH4 = N3.frac (5508680208922855549007476) (49524514307779007972261259) := rfl
  have hInt19 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49524514307779007972261259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (222970683401946152107695128581410147679234704751371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5956396947410218756225 : Int) * (5508680208922855549007476 : Int) * (222970683401946152107695128581410147679234704751371 : Int) = (32811885980687182894375745876864958337946538100 : Int) * 4502228573434455270205569 * 49524514307779007972261259 := rfl
  have hBridge23 : ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH4) = N3.frac (32811885980687182894375745876864958337946538100) (222970683401946152107695128581410147679234704751371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (222970683401946152107695128581410147679234704751371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1560794783813623064753865900069871033754642933259597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 222970683401946152107695128581410147679234704751371 + (32811885980687182894375745876864958337946538100 : Int) * 7) * (1560794783813623064753865900069871033754642933259597 : Int) = (223200366603810962387955758802548202387600330518071 : Int) * 7 * 222970683401946152107695128581410147679234704751371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH4)) = N3.frac (223200366603810962387955758802548202387600330518071) (1560794783813623064753865900069871033754642933259597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1560794783813623064753865900069871033754642933259597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1560794783813623064753865900069871033754642933259597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (223200366603810962387955758802548202387600330518071 : Int) * 1560794783813623064753865900069871033754642933259597 = (223200366603810962387955758802548202387600330518071 : Int) * 1560794783813623064753865900069871033754642933259597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH4)) = q11EdgeS004G001082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P06LogY ^ 2) 3 2 q11EdgeS004G001082P06LogH4 q11EdgeS004G001082P06LogH3 q11EdgeS004G001082P06LogH4_exact hBridge32
theorem q11EdgeS004G001082P06LogH2_exact : hsum (q11EdgeS004G001082P06LogY ^ 2) 2 4 = q11EdgeS004G001082P06LogH2 := by
  have hBridge1 : q11EdgeS004G001082P06LogY = N3.frac (-77177697215) (2121845558337) := rfl
  have hInt2 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77177697215 : Int) * (-77177697215 : Int) * (4502228573434455270205569 : Int) = (5956396947410218756225 : Int) * 2121845558337 * 2121845558337 := rfl
  have hBridge6 : (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) = N3.frac (5956396947410218756225) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P06LogY ^ 2) = (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) := pow_two q11EdgeS004G001082P06LogY
  have hBridge8 : (q11EdgeS004G001082P06LogY ^ 2) = N3.frac (5956396947410218756225) (4502228573434455270205569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P06LogH2 = N3.frac (7033702222864646095082424183052778907331327924271895867804263182850963305568) (35135274364765735941619372643472935187761185917902027338629396939367160478465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P06LogH3 = N3.frac (223200366603810962387955758802548202387600330518071) (1560794783813623064753865900069871033754642933259597) := rfl
  have hInt19 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1560794783813623064753865900069871033754642933259597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7027054872953147188323874528694587037552237183580405467725879387873432095693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5956396947410218756225 : Int) * (223200366603810962387955758802548202387600330518071 : Int) * (7027054872953147188323874528694587037552237183580405467725879387873432095693 : Int) = (1329469982299781351709930871638373955818148138298080015676758995506241975 : Int) * 4502228573434455270205569 * 1560794783813623064753865900069871033754642933259597 := rfl
  have hBridge23 : ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH3) = N3.frac (1329469982299781351709930871638373955818148138298080015676758995506241975) (7027054872953147188323874528694587037552237183580405467725879387873432095693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7027054872953147188323874528694587037552237183580405467725879387873432095693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35135274364765735941619372643472935187761185917902027338629396939367160478465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7027054872953147188323874528694587037552237183580405467725879387873432095693 + (1329469982299781351709930871638373955818148138298080015676758995506241975 : Int) * 5) * (35135274364765735941619372643472935187761185917902027338629396939367160478465 : Int) = (7033702222864646095082424183052778907331327924271895867804263182850963305568 : Int) * 5 * 7027054872953147188323874528694587037552237183580405467725879387873432095693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH3)) = N3.frac (7033702222864646095082424183052778907331327924271895867804263182850963305568) (35135274364765735941619372643472935187761185917902027338629396939367160478465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35135274364765735941619372643472935187761185917902027338629396939367160478465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35135274364765735941619372643472935187761185917902027338629396939367160478465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7033702222864646095082424183052778907331327924271895867804263182850963305568 : Int) * 35135274364765735941619372643472935187761185917902027338629396939367160478465 = (7033702222864646095082424183052778907331327924271895867804263182850963305568 : Int) * 35135274364765735941619372643472935187761185917902027338629396939367160478465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH3)) = q11EdgeS004G001082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P06LogY ^ 2) 2 3 q11EdgeS004G001082P06LogH3 q11EdgeS004G001082P06LogH2 q11EdgeS004G001082P06LogH3_exact hBridge32
theorem q11EdgeS004G001082P06LogH1_exact : hsum (q11EdgeS004G001082P06LogY ^ 2) 1 5 = q11EdgeS004G001082P06LogH1 := by
  have hBridge1 : q11EdgeS004G001082P06LogY = N3.frac (-77177697215) (2121845558337) := rfl
  have hInt2 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77177697215 : Int) * (-77177697215 : Int) * (4502228573434455270205569 : Int) = (5956396947410218756225 : Int) * 2121845558337 * 2121845558337 := rfl
  have hBridge6 : (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) = N3.frac (5956396947410218756225) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P06LogY ^ 2) = (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) := pow_two q11EdgeS004G001082P06LogY
  have hBridge8 : (q11EdgeS004G001082P06LogY ^ 2) = N3.frac (5956396947410218756225) (4502228573434455270205569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P06LogH1 = N3.frac (10554181516523681084676027589661246618335406934689237816970634058524599364439190790022103748778603599) (31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P06LogH2 = N3.frac (7033702222864646095082424183052778907331327924271895867804263182850963305568) (35135274364765735941619372643472935187761185917902027338629396939367160478465) := rfl
  have hInt19 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35135274364765735941619372643472935187761185917902027338629396939367160478465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5956396947410218756225 : Int) * (7033702222864646095082424183052778907331327924271895867804263182850963305568 : Int) * (31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317 : Int) = (8379104489852689634500995198988811312144818050496867923992731385506272490783189043529843915432160 : Int) * 4502228573434455270205569 * 35135274364765735941619372643472935187761185917902027338629396939367160478465 := rfl
  have hBridge23 : ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH2) = N3.frac (8379104489852689634500995198988811312144818050496867923992731385506272490783189043529843915432160) (31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317 + (8379104489852689634500995198988811312144818050496867923992731385506272490783189043529843915432160 : Int) * 3) * (31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317 : Int) = (10554181516523681084676027589661246618335406934689237816970634058524599364439190790022103748778603599 : Int) * 3 * 31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH2)) = N3.frac (10554181516523681084676027589661246618335406934689237816970634058524599364439190790022103748778603599) (31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10554181516523681084676027589661246618335406934689237816970634058524599364439190790022103748778603599 : Int) * 31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317 = (10554181516523681084676027589661246618335406934689237816970634058524599364439190790022103748778603599 : Int) * 31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH2)) = q11EdgeS004G001082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P06LogY ^ 2) 1 4 q11EdgeS004G001082P06LogH2 q11EdgeS004G001082P06LogH1 q11EdgeS004G001082P06LogH2_exact hBridge32
theorem q11EdgeS004G001082P06LogH0_exact : hsum (q11EdgeS004G001082P06LogY ^ 2) 0 6 = q11EdgeS004G001082P06LogH0 := by
  have hBridge1 : q11EdgeS004G001082P06LogY = N3.frac (-77177697215) (2121845558337) := rfl
  have hInt2 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77177697215 : Int) * (-77177697215 : Int) * (4502228573434455270205569 : Int) = (5956396947410218756225 : Int) * 2121845558337 * 2121845558337 := rfl
  have hBridge6 : (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) = N3.frac (5956396947410218756225) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P06LogY ^ 2) = (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) := pow_two q11EdgeS004G001082P06LogY
  have hBridge8 : (q11EdgeS004G001082P06LogY ^ 2) = N3.frac (5956396947410218756225) (4502228573434455270205569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P06LogH0 = N3.frac (142501703742325537044848819494963987885132640947513570143959227351224089277900518233715748867489555172719612080791826547285148) (142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P06LogH1 = N3.frac (10554181516523681084676027589661246618335406934689237816970634058524599364439190790022103748778603599) (31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317) := rfl
  have hInt19 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5956396947410218756225 : Int) * (10554181516523681084676027589661246618335406934689237816970634058524599364439190790022103748778603599 : Int) * (142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373 : Int) = (62864894567435007280647167959460377066571713344642142439388288439021070679581321398684847172270471996088680884274088653775 : Int) * 4502228573434455270205569 * 31637407236101485185124579783386773421069786349916222847139923981417279275845222802935721714589514317 := rfl
  have hBridge23 : ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH1) = N3.frac (62864894567435007280647167959460377066571713344642142439388288439021070679581321398684847172270471996088680884274088653775) (142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373 + (62864894567435007280647167959460377066571713344642142439388288439021070679581321398684847172270471996088680884274088653775 : Int) * 1) * (142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373 : Int) = (142501703742325537044848819494963987885132640947513570143959227351224089277900518233715748867489555172719612080791826547285148 : Int) * 1 * 142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH1)) = N3.frac (142501703742325537044848819494963987885132640947513570143959227351224089277900518233715748867489555172719612080791826547285148) (142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142501703742325537044848819494963987885132640947513570143959227351224089277900518233715748867489555172719612080791826547285148 : Int) * 142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373 = (142501703742325537044848819494963987885132640947513570143959227351224089277900518233715748867489555172719612080791826547285148 : Int) * 142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P06LogY ^ 2) * q11EdgeS004G001082P06LogH1)) = q11EdgeS004G001082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P06LogY ^ 2) 0 5 q11EdgeS004G001082P06LogH1 q11EdgeS004G001082P06LogH0 q11EdgeS004G001082P06LogH1_exact hBridge32
theorem q11EdgeS004G001082P06LogP0_exact : (q11EdgeS004G001082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P06LogP0 := by
  have hBridge1 : q11EdgeS004G001082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082P06LogP1_exact : (q11EdgeS004G001082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P06LogP1 := by
  have hBridge1 : q11EdgeS004G001082P06LogP1 = N3.frac (5956396947410218756225) (4502228573434455270205569) := rfl
  have hBridge2 : q11EdgeS004G001082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P06LogY = N3.frac (-77177697215) (2121845558337) := rfl
  have hInt4 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77177697215 : Int) * (-77177697215 : Int) * (4502228573434455270205569 : Int) = (5956396947410218756225 : Int) * 2121845558337 * 2121845558337 := rfl
  have hBridge8 : (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) = N3.frac (5956396947410218756225) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P06LogY ^ 2) = (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) := pow_two q11EdgeS004G001082P06LogY
  have hBridge10 : (q11EdgeS004G001082P06LogY ^ 2) = N3.frac (5956396947410218756225) (4502228573434455270205569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5956396947410218756225 : Int) * (4502228573434455270205569 : Int) = (5956396947410218756225 : Int) * 1 * 4502228573434455270205569 := rfl
  have hBridge15 : (q11EdgeS004G001082P06LogP0 * (q11EdgeS004G001082P06LogY ^ 2)) = N3.frac (5956396947410218756225) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5956396947410218756225 : Int) * 4502228573434455270205569 = (5956396947410218756225 : Int) * 4502228573434455270205569 := rfl
  have hBridge19 : (q11EdgeS004G001082P06LogP0 * (q11EdgeS004G001082P06LogY ^ 2)) = q11EdgeS004G001082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P06LogY ^ 2) 0 q11EdgeS004G001082P06LogP0 q11EdgeS004G001082P06LogP1 q11EdgeS004G001082P06LogP0_exact hBridge19
theorem q11EdgeS004G001082P06LogP2_exact : (q11EdgeS004G001082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P06LogP2 := by
  have hBridge1 : q11EdgeS004G001082P06LogP2 = N3.frac (35478664595117772303529733918108785976250625) (20270062127449650191608648052855467970839518613761) := rfl
  have hBridge2 : q11EdgeS004G001082P06LogP1 = N3.frac (5956396947410218756225) (4502228573434455270205569) := rfl
  have hBridge3 : q11EdgeS004G001082P06LogY = N3.frac (-77177697215) (2121845558337) := rfl
  have hInt4 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77177697215 : Int) * (-77177697215 : Int) * (4502228573434455270205569 : Int) = (5956396947410218756225 : Int) * 2121845558337 * 2121845558337 := rfl
  have hBridge8 : (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) = N3.frac (5956396947410218756225) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P06LogY ^ 2) = (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) := pow_two q11EdgeS004G001082P06LogY
  have hBridge10 : (q11EdgeS004G001082P06LogY ^ 2) = N3.frac (5956396947410218756225) (4502228573434455270205569) := hBridge9.trans hBridge8
  have hInt11 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20270062127449650191608648052855467970839518613761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5956396947410218756225 : Int) * (5956396947410218756225 : Int) * (20270062127449650191608648052855467970839518613761 : Int) = (35478664595117772303529733918108785976250625 : Int) * 4502228573434455270205569 * 4502228573434455270205569 := rfl
  have hBridge15 : (q11EdgeS004G001082P06LogP1 * (q11EdgeS004G001082P06LogY ^ 2)) = N3.frac (35478664595117772303529733918108785976250625) (20270062127449650191608648052855467970839518613761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20270062127449650191608648052855467970839518613761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20270062127449650191608648052855467970839518613761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35478664595117772303529733918108785976250625 : Int) * 20270062127449650191608648052855467970839518613761 = (35478664595117772303529733918108785976250625 : Int) * 20270062127449650191608648052855467970839518613761 := rfl
  have hBridge19 : (q11EdgeS004G001082P06LogP1 * (q11EdgeS004G001082P06LogY ^ 2)) = q11EdgeS004G001082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P06LogY ^ 2) 1 q11EdgeS004G001082P06LogP1 q11EdgeS004G001082P06LogP2 q11EdgeS004G001082P06LogP1_exact hBridge19
theorem q11EdgeS004G001082P06LogP3_exact : (q11EdgeS004G001082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P06LogP3 := by
  have hBridge1 : q11EdgeS004G001082P06LogP3 = N3.frac (211325009492550503716918820195292241428007419444264128776378890625) (91260452895495418030180188684345286201977106280265006074362069972382235009) := rfl
  have hBridge2 : q11EdgeS004G001082P06LogP2 = N3.frac (35478664595117772303529733918108785976250625) (20270062127449650191608648052855467970839518613761) := rfl
  have hBridge3 : q11EdgeS004G001082P06LogY = N3.frac (-77177697215) (2121845558337) := rfl
  have hInt4 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77177697215 : Int) * (-77177697215 : Int) * (4502228573434455270205569 : Int) = (5956396947410218756225 : Int) * 2121845558337 * 2121845558337 := rfl
  have hBridge8 : (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) = N3.frac (5956396947410218756225) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P06LogY ^ 2) = (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) := pow_two q11EdgeS004G001082P06LogY
  have hBridge10 : (q11EdgeS004G001082P06LogY ^ 2) = N3.frac (5956396947410218756225) (4502228573434455270205569) := hBridge9.trans hBridge8
  have hInt11 : (20270062127449650191608648052855467970839518613761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (91260452895495418030180188684345286201977106280265006074362069972382235009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35478664595117772303529733918108785976250625 : Int) * (5956396947410218756225 : Int) * (91260452895495418030180188684345286201977106280265006074362069972382235009 : Int) = (211325009492550503716918820195292241428007419444264128776378890625 : Int) * 20270062127449650191608648052855467970839518613761 * 4502228573434455270205569 := rfl
  have hBridge15 : (q11EdgeS004G001082P06LogP2 * (q11EdgeS004G001082P06LogY ^ 2)) = N3.frac (211325009492550503716918820195292241428007419444264128776378890625) (91260452895495418030180188684345286201977106280265006074362069972382235009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (91260452895495418030180188684345286201977106280265006074362069972382235009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (91260452895495418030180188684345286201977106280265006074362069972382235009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (211325009492550503716918820195292241428007419444264128776378890625 : Int) * 91260452895495418030180188684345286201977106280265006074362069972382235009 = (211325009492550503716918820195292241428007419444264128776378890625 : Int) * 91260452895495418030180188684345286201977106280265006074362069972382235009 := rfl
  have hBridge19 : (q11EdgeS004G001082P06LogP2 * (q11EdgeS004G001082P06LogY ^ 2)) = q11EdgeS004G001082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P06LogY ^ 2) 2 q11EdgeS004G001082P06LogP2 q11EdgeS004G001082P06LogP3 q11EdgeS004G001082P06LogP2_exact hBridge19
theorem q11EdgeS004G001082P06LogP4_exact : (q11EdgeS004G001082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P06LogP4 := by
  have hBridge1 : q11EdgeS004G001082P06LogP4 = N3.frac (1258735641452863322136037798895832328524377508350152914789735981451026301546532812890625) (410875418650668638767851685498529524948958264284626270742076934823601029556431464973191191098565121) := rfl
  have hBridge2 : q11EdgeS004G001082P06LogP3 = N3.frac (211325009492550503716918820195292241428007419444264128776378890625) (91260452895495418030180188684345286201977106280265006074362069972382235009) := rfl
  have hBridge3 : q11EdgeS004G001082P06LogY = N3.frac (-77177697215) (2121845558337) := rfl
  have hInt4 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77177697215 : Int) * (-77177697215 : Int) * (4502228573434455270205569 : Int) = (5956396947410218756225 : Int) * 2121845558337 * 2121845558337 := rfl
  have hBridge8 : (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) = N3.frac (5956396947410218756225) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P06LogY ^ 2) = (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) := pow_two q11EdgeS004G001082P06LogY
  have hBridge10 : (q11EdgeS004G001082P06LogY ^ 2) = N3.frac (5956396947410218756225) (4502228573434455270205569) := hBridge9.trans hBridge8
  have hInt11 : (91260452895495418030180188684345286201977106280265006074362069972382235009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (410875418650668638767851685498529524948958264284626270742076934823601029556431464973191191098565121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211325009492550503716918820195292241428007419444264128776378890625 : Int) * (5956396947410218756225 : Int) * (410875418650668638767851685498529524948958264284626270742076934823601029556431464973191191098565121 : Int) = (1258735641452863322136037798895832328524377508350152914789735981451026301546532812890625 : Int) * 91260452895495418030180188684345286201977106280265006074362069972382235009 * 4502228573434455270205569 := rfl
  have hBridge15 : (q11EdgeS004G001082P06LogP3 * (q11EdgeS004G001082P06LogY ^ 2)) = N3.frac (1258735641452863322136037798895832328524377508350152914789735981451026301546532812890625) (410875418650668638767851685498529524948958264284626270742076934823601029556431464973191191098565121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (410875418650668638767851685498529524948958264284626270742076934823601029556431464973191191098565121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (410875418650668638767851685498529524948958264284626270742076934823601029556431464973191191098565121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1258735641452863322136037798895832328524377508350152914789735981451026301546532812890625 : Int) * 410875418650668638767851685498529524948958264284626270742076934823601029556431464973191191098565121 = (1258735641452863322136037798895832328524377508350152914789735981451026301546532812890625 : Int) * 410875418650668638767851685498529524948958264284626270742076934823601029556431464973191191098565121 := rfl
  have hBridge19 : (q11EdgeS004G001082P06LogP3 * (q11EdgeS004G001082P06LogY ^ 2)) = q11EdgeS004G001082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P06LogY ^ 2) 3 q11EdgeS004G001082P06LogP3 q11EdgeS004G001082P06LogP4 q11EdgeS004G001082P06LogP3_exact hBridge19
theorem q11EdgeS004G001082P06LogP5_exact : (q11EdgeS004G001082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P06LogP5 := by
  have hBridge1 : q11EdgeS004G001082P06LogP5 = N3.frac (7497529132346278705632244207991302588759138221955733559704498827344545594255439105307221479387017834462890625) (1849855049970884442046339900350708149455403496547648415604153754062143742950921258601520311952172528580824979219578603358849) := rfl
  have hBridge2 : q11EdgeS004G001082P06LogP4 = N3.frac (1258735641452863322136037798895832328524377508350152914789735981451026301546532812890625) (410875418650668638767851685498529524948958264284626270742076934823601029556431464973191191098565121) := rfl
  have hBridge3 : q11EdgeS004G001082P06LogY = N3.frac (-77177697215) (2121845558337) := rfl
  have hInt4 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77177697215 : Int) * (-77177697215 : Int) * (4502228573434455270205569 : Int) = (5956396947410218756225 : Int) * 2121845558337 * 2121845558337 := rfl
  have hBridge8 : (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) = N3.frac (5956396947410218756225) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P06LogY ^ 2) = (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) := pow_two q11EdgeS004G001082P06LogY
  have hBridge10 : (q11EdgeS004G001082P06LogY ^ 2) = N3.frac (5956396947410218756225) (4502228573434455270205569) := hBridge9.trans hBridge8
  have hInt11 : (410875418650668638767851685498529524948958264284626270742076934823601029556431464973191191098565121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1849855049970884442046339900350708149455403496547648415604153754062143742950921258601520311952172528580824979219578603358849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1258735641452863322136037798895832328524377508350152914789735981451026301546532812890625 : Int) * (5956396947410218756225 : Int) * (1849855049970884442046339900350708149455403496547648415604153754062143742950921258601520311952172528580824979219578603358849 : Int) = (7497529132346278705632244207991302588759138221955733559704498827344545594255439105307221479387017834462890625 : Int) * 410875418650668638767851685498529524948958264284626270742076934823601029556431464973191191098565121 * 4502228573434455270205569 := rfl
  have hBridge15 : (q11EdgeS004G001082P06LogP4 * (q11EdgeS004G001082P06LogY ^ 2)) = N3.frac (7497529132346278705632244207991302588759138221955733559704498827344545594255439105307221479387017834462890625) (1849855049970884442046339900350708149455403496547648415604153754062143742950921258601520311952172528580824979219578603358849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1849855049970884442046339900350708149455403496547648415604153754062143742950921258601520311952172528580824979219578603358849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1849855049970884442046339900350708149455403496547648415604153754062143742950921258601520311952172528580824979219578603358849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7497529132346278705632244207991302588759138221955733559704498827344545594255439105307221479387017834462890625 : Int) * 1849855049970884442046339900350708149455403496547648415604153754062143742950921258601520311952172528580824979219578603358849 = (7497529132346278705632244207991302588759138221955733559704498827344545594255439105307221479387017834462890625 : Int) * 1849855049970884442046339900350708149455403496547648415604153754062143742950921258601520311952172528580824979219578603358849 := rfl
  have hBridge19 : (q11EdgeS004G001082P06LogP4 * (q11EdgeS004G001082P06LogY ^ 2)) = q11EdgeS004G001082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P06LogY ^ 2) 4 q11EdgeS004G001082P06LogP4 q11EdgeS004G001082P06LogP5 q11EdgeS004G001082P06LogP4_exact hBridge19
theorem q11EdgeS004G001082P06LogP6_exact : (q11EdgeS004G001082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P06LogP6 := by
  have hBridge1 : q11EdgeS004G001082P06LogP6 = N3.frac (44658259637026560504470804971869489863495779777186536091682858045229602782215648738209615251594011652414060035010181808105712890625) (8328470262690938028638431034604437649047736062138971955318150590671976746636717566840240688960085829351370633353379216759061761754158203098105230081) := rfl
  have hBridge2 : q11EdgeS004G001082P06LogP5 = N3.frac (7497529132346278705632244207991302588759138221955733559704498827344545594255439105307221479387017834462890625) (1849855049970884442046339900350708149455403496547648415604153754062143742950921258601520311952172528580824979219578603358849) := rfl
  have hBridge3 : q11EdgeS004G001082P06LogY = N3.frac (-77177697215) (2121845558337) := rfl
  have hInt4 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77177697215 : Int) * (-77177697215 : Int) * (4502228573434455270205569 : Int) = (5956396947410218756225 : Int) * 2121845558337 * 2121845558337 := rfl
  have hBridge8 : (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) = N3.frac (5956396947410218756225) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P06LogY ^ 2) = (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) := pow_two q11EdgeS004G001082P06LogY
  have hBridge10 : (q11EdgeS004G001082P06LogY ^ 2) = N3.frac (5956396947410218756225) (4502228573434455270205569) := hBridge9.trans hBridge8
  have hInt11 : (1849855049970884442046339900350708149455403496547648415604153754062143742950921258601520311952172528580824979219578603358849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8328470262690938028638431034604437649047736062138971955318150590671976746636717566840240688960085829351370633353379216759061761754158203098105230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7497529132346278705632244207991302588759138221955733559704498827344545594255439105307221479387017834462890625 : Int) * (5956396947410218756225 : Int) * (8328470262690938028638431034604437649047736062138971955318150590671976746636717566840240688960085829351370633353379216759061761754158203098105230081 : Int) = (44658259637026560504470804971869489863495779777186536091682858045229602782215648738209615251594011652414060035010181808105712890625 : Int) * 1849855049970884442046339900350708149455403496547648415604153754062143742950921258601520311952172528580824979219578603358849 * 4502228573434455270205569 := rfl
  have hBridge15 : (q11EdgeS004G001082P06LogP5 * (q11EdgeS004G001082P06LogY ^ 2)) = N3.frac (44658259637026560504470804971869489863495779777186536091682858045229602782215648738209615251594011652414060035010181808105712890625) (8328470262690938028638431034604437649047736062138971955318150590671976746636717566840240688960085829351370633353379216759061761754158203098105230081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8328470262690938028638431034604437649047736062138971955318150590671976746636717566840240688960085829351370633353379216759061761754158203098105230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8328470262690938028638431034604437649047736062138971955318150590671976746636717566840240688960085829351370633353379216759061761754158203098105230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44658259637026560504470804971869489863495779777186536091682858045229602782215648738209615251594011652414060035010181808105712890625 : Int) * 8328470262690938028638431034604437649047736062138971955318150590671976746636717566840240688960085829351370633353379216759061761754158203098105230081 = (44658259637026560504470804971869489863495779777186536091682858045229602782215648738209615251594011652414060035010181808105712890625 : Int) * 8328470262690938028638431034604437649047736062138971955318150590671976746636717566840240688960085829351370633353379216759061761754158203098105230081 := rfl
  have hBridge19 : (q11EdgeS004G001082P06LogP5 * (q11EdgeS004G001082P06LogY ^ 2)) = q11EdgeS004G001082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P06LogY ^ 2) 5 q11EdgeS004G001082P06LogP5 q11EdgeS004G001082P06LogP6 q11EdgeS004G001082P06LogP5_exact hBridge19
def q11EdgeS004G001082P06LogPositive : QI := ⟨((85262901137 : Rat) / 137438953472), ((341051604549 : Rat) / 549755813888)⟩
theorem q11EdgeS004G001082P06LogPositive_exact : logPos q11EdgeS004G001082P06LogArgument q11EdgeS004G001082P06LogK = q11EdgeS004G001082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082P06LogArgument q11EdgeS004G001082P06LogK q11EdgeS004G001082P06LogDown q11EdgeS004G001082P06LogUp q11EdgeS004G001082P06LogY q11EdgeS004G001082P06LogH0 q11EdgeS004G001082P06LogP6 q11EdgeS004G001082P06LogPositive
    q11EdgeS004G001082P06LogDown_exact q11EdgeS004G001082P06LogUp_exact q11EdgeS004G001082P06LogY_exact q11EdgeS004G001082P06LogH0_exact q11EdgeS004G001082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P06LogDown = N3.frac (1022333930561) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082P06LogUp = N3.frac (511166965281) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G001082P06LogY = N3.frac (-77177697215) (2121845558337) := rfl
  have hBridge7 : q11EdgeS004G001082P06LogH0 = N3.frac (142501703742325537044848819494963987885132640947513570143959227351224089277900518233715748867489555172719612080791826547285148) (142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373) := rfl
  have hBridge8 : q11EdgeS004G001082P06LogP6 = N3.frac (44658259637026560504470804971869489863495779777186536091682858045229602782215648738209615251594011652414060035010181808105712890625) (8328470262690938028638431034604437649047736062138971955318150590671976746636717566840240688960085829351370633353379216759061761754158203098105230081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1022333930561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022333930560 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2121845558337 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2121845558336 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-77177697215 : Int) * 1 < (0 : Int) * 2121845558337 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77177697214 rfl
  have hBridge16 : q11EdgeS004G001082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G001082P06LogY) = N3.frac (77177697215) (2121845558337) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-77177697215) (2121845558337))
  have hInt18 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (302233217543795255758619255960893554213079323945260067033561616500757565848377336497831653518562702867698492456346725180767802738049906701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-77177697215 : Int) * (142501703742325537044848819494963987885132640947513570143959227351224089277900518233715748867489555172719612080791826547285148 : Int) * (302233217543795255758619255960893554213079323945260067033561616500757565848377336497831653518562702867698492456346725180767802738049906701 : Int) = (-10997953344046832678009608066432519874327695163160513023674149209818119221903934187133300670472088046295191249263607706713172032610462820 : Int) * 2121845558337 * 142438838847758102037568172327004527508066069234168928001519839062785068207220936912317064020317284700723523399907552458631373 := rfl
  have hBridge22 : (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogH0) = N3.frac (-10997953344046832678009608066432519874327695163160513023674149209818119221903934187133300670472088046295191249263607706713172032610462820) (302233217543795255758619255960893554213079323945260067033561616500757565848377336497831653518562702867698492456346725180767802738049906701) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (302233217543795255758619255960893554213079323945260067033561616500757565848377336497831653518562702867698492456346725180767802738049906701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (302233217543795255758619255960893554213079323945260067033561616500757565848377336497831653518562702867698492456346725180767802738049906701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10997953344046832678009608066432519874327695163160513023674149209818119221903934187133300670472088046295191249263607706713172032610462820 : Int) * (302233217543795255758619255960893554213079323945260067033561616500757565848377336497831653518562702867698492456346725180767802738049906701 : Int) = (-21995906688093665356019216132865039748655390326321026047348298419636238443807868374266601340944176092590382498527215413426344065220925640 : Int) * 1 * 302233217543795255758619255960893554213079323945260067033561616500757565848377336497831653518562702867698492456346725180767802738049906701 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogH0)) = N3.frac (-21995906688093665356019216132865039748655390326321026047348298419636238443807868374266601340944176092590382498527215413426344065220925640) (302233217543795255758619255960893554213079323945260067033561616500757565848377336497831653518562702867698492456346725180767802738049906701) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8328470262690938028638431034604437649047736062138971955318150590671976746636717566840240688960085829351370633353379216759061761754158203098105230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17671727634632554461446577794515921571381597181135076675019225856534626843986866772517106621545978868487500724083926238809823151473518684984127735107999292735297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77177697215 : Int) * (44658259637026560504470804971869489863495779777186536091682858045229602782215648738209615251594011652414060035010181808105712890625 : Int) * (17671727634632554461446577794515921571381597181135076675019225856534626843986866772517106621545978868487500724083926238809823151473518684984127735107999292735297 : Int) = (3446621640415291689526925439926260081181388973074022647058569098020557058680560925152338487089168677417194149190848111028083942184378662109375 : Int) * 2121845558337 * 8328470262690938028638431034604437649047736062138971955318150590671976746636717566840240688960085829351370633353379216759061761754158203098105230081 := rfl
  have hBridge32 : ((-q11EdgeS004G001082P06LogY) * q11EdgeS004G001082P06LogP6) = N3.frac (3446621640415291689526925439926260081181388973074022647058569098020557058680560925152338487089168677417194149190848111028083942184378662109375) (17671727634632554461446577794515921571381597181135076675019225856534626843986866772517106621545978868487500724083926238809823151473518684984127735107999292735297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2121845558337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-77177697215 : Int) * (-77177697215 : Int) * (4502228573434455270205569 : Int) = (5956396947410218756225 : Int) * 2121845558337 * 2121845558337 := rfl
  have hBridge37 : (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) = N3.frac (5956396947410218756225) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G001082P06LogY ^ 2) = (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogY) := pow_two q11EdgeS004G001082P06LogY
  have hBridge39 : (q11EdgeS004G001082P06LogY ^ 2) = N3.frac (5956396947410218756225) (4502228573434455270205569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4502228573434455270205569 - (5956396947410218756225 : Int) * 1) * (4502228573434455270205569 : Int) = (4496272176487045051449344 : Int) * 1 * 4502228573434455270205569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G001082P06LogY ^ 2)) = N3.frac (4496272176487045051449344) (4502228573434455270205569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (17671727634632554461446577794515921571381597181135076675019225856534626843986866772517106621545978868487500724083926238809823151473518684984127735107999292735297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4502228573434455270205569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (17648348140939257959696130788744178266476267605243319791028371178563923402947136026576168231662205524467954654183880165031330638979287189382345914016364727631872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4496272176487045051449344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3446621640415291689526925439926260081181388973074022647058569098020557058680560925152338487089168677417194149190848111028083942184378662109375 : Int) * 4502228573434455270205569 * (17648348140939257959696130788744178266476267605243319791028371178563923402947136026576168231662205524467954654183880165031330638979287189382345914016364727631872 : Int) = (3446621640415291689526925439926260081181388973074022647058569098020557058680560925152338487089168677417194149190848111028083942184378662109375 : Int) * 17671727634632554461446577794515921571381597181135076675019225856534626843986866772517106621545978868487500724083926238809823151473518684984127735107999292735297 * (4496272176487045051449344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G001082P06LogY) * q11EdgeS004G001082P06LogP6) / ((1 : Rat) - (q11EdgeS004G001082P06LogY ^ 2))) = N3.frac (3446621640415291689526925439926260081181388973074022647058569098020557058680560925152338487089168677417194149190848111028083942184378662109375) (17648348140939257959696130788744178266476267605243319791028371178563923402947136026576168231662205524467954654183880165031330638979287189382345914016364727631872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17648348140939257959696130788744178266476267605243319791028371178563923402947136026576168231662205524467954654183880165031330638979287189382345914016364727631872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8824174070469628979848065394372089133238133802621659895514185589281961701473568013288084115831102762233977327091940082515665319489643594691172957008182363815936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3446621640415291689526925439926260081181388973074022647058569098020557058680560925152338487089168677417194149190848111028083942184378662109375 : Int) * (8824174070469628979848065394372089133238133802621659895514185589281961701473568013288084115831102762233977327091940082515665319489643594691172957008182363815936 : Int) = (3446621640415291689526925439926260081181388973074022647058569098020557058680560925152338487089168677417194149190848111028083942184378662109375 : Int) * 1 * 17648348140939257959696130788744178266476267605243319791028371178563923402947136026576168231662205524467954654183880165031330638979287189382345914016364727631872 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G001082P06LogY) * q11EdgeS004G001082P06LogP6) / ((1 : Rat) - (q11EdgeS004G001082P06LogY ^ 2)))) = N3.frac (3446621640415291689526925439926260081181388973074022647058569098020557058680560925152338487089168677417194149190848111028083942184378662109375) (8824174070469628979848065394372089133238133802621659895514185589281961701473568013288084115831102762233977327091940082515665319489643594691172957008182363815936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G001082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G001082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G001082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G001082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((511166965281 : Int) * 1099511627776 - (1022333930561 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G001082P06LogUp - q11EdgeS004G001082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1022333930561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1022333930561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1022333930561 : Int) = (1 : Int) * 1099511627776 * (1022333930561 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G001082P06LogUp - q11EdgeS004G001082P06LogDown) / q11EdgeS004G001082P06LogDown) = N3.frac (1) (1022333930561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (302233217543795255758619255960893554213079323945260067033561616500757565848377336497831653518562702867698492456346725180767802738049906701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8824174070469628979848065394372089133238133802621659895514185589281961701473568013288084115831102762233977327091940082515665319489643594691172957008182363815936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (679461403426161431448301035366650863259336302801867811954592290374711051013464737023182476918994912692016254186079386353706229600702556791220317689630042013827072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21995906688093665356019216132865039748655390326321026047348298419636238443807868374266601340944176092590382498527215413426344065220925640 : Int) * 8824174070469628979848065394372089133238133802621659895514185589281961701473568013288084115831102762233977327091940082515665319489643594691172957008182363815936 - (3446621640415291689526925439926260081181388973074022647058569098020557058680560925152338487089168677417194149190848111028083942184378662109375 : Int) * 302233217543795255758619255960893554213079323945260067033561616500757565848377336497831653518562702867698492456346725180767802738049906701) * (679461403426161431448301035366650863259336302801867811954592290374711051013464737023182476918994912692016254186079386353706229600702556791220317689630042013827072 : Int) = (-49449791619140428028740808637220194908153078699903921273062526551474077074994562057818325433009168876140969975585569696324367255292309629570819969318976607811955 : Int) * 302233217543795255758619255960893554213079323945260067033561616500757565848377336497831653518562702867698492456346725180767802738049906701 * 8824174070469628979848065394372089133238133802621659895514185589281961701473568013288084115831102762233977327091940082515665319489643594691172957008182363815936 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P06LogY) * q11EdgeS004G001082P06LogP6) / ((1 : Rat) - (q11EdgeS004G001082P06LogY ^ 2))))) = N3.frac (-49449791619140428028740808637220194908153078699903921273062526551474077074994562057818325433009168876140969975585569696324367255292309629570819969318976607811955) (679461403426161431448301035366650863259336302801867811954592290374711051013464737023182476918994912692016254186079386353706229600702556791220317689630042013827072) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G001082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (679461403426161431448301035366650863259336302801867811954592290374711051013464737023182476918994912692016254186079386353706229600702556791220317689630042013827072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (323992444718437877391958730395627433423679496193822771050735612094264531618816727172461737117288071008690001576461499382832636642791059871301802487196942336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-49449791619140428028740808637220194908153078699903921273062526551474077074994562057818325433009168876140969975585569696324367255292309629570819969318976607811955 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 679461403426161431448301035366650863259336302801867811954592290374711051013464737023182476918994912692016254186079386353706229600702556791220317689630042013827072) * (323992444718437877391958730395627433423679496193822771050735612094264531618816727172461737117288071008690001576461499382832636642791059871301802487196942336000000000000000000000 : Int) = (200994951469901529399291704398710572572690136875913655520670930663082591456305958161805146538959355750625311069316145938251081384095533260125746497628725869698874193262133418737 : Int) * 679461403426161431448301035366650863259336302801867811954592290374711051013464737023182476918994912692016254186079386353706229600702556791220317689630042013827072 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P06LogY) * q11EdgeS004G001082P06LogP6) / ((1 : Rat) - (q11EdgeS004G001082P06LogY ^ 2))))) + ((q11EdgeS004G001082P06LogK : Rat) * L2.lo)) = N3.frac (200994951469901529399291704398710572572690136875913655520670930663082591456305958161805146538959355750625311069316145938251081384095533260125746497628725869698874193262133418737) (323992444718437877391958730395627433423679496193822771050735612094264531618816727172461737117288071008690001576461499382832636642791059871301802487196942336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (302233217543795255758619255960893554213079323945260067033561616500757565848377336497831653518562702867698492456346725180767802738049906701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8824174070469628979848065394372089133238133802621659895514185589281961701473568013288084115831102762233977327091940082515665319489643594691172957008182363815936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (226487134475387143816100345122216954419778767600622603984864096791570350337821579007727492306331637564005418062026462117902076533567518930406772563210014004609024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21995906688093665356019216132865039748655390326321026047348298419636238443807868374266601340944176092590382498527215413426344065220925640 : Int) * 8824174070469628979848065394372089133238133802621659895514185589281961701473568013288084115831102762233977327091940082515665319489643594691172957008182363815936 + (3446621640415291689526925439926260081181388973074022647058569098020557058680560925152338487089168677417194149190848111028083942184378662109375 : Int) * 302233217543795255758619255960893554213079323945260067033561616500757565848377336497831653518562702867698492456346725180767802738049906701) * (226487134475387143816100345122216954419778767600622603984864096791570350337821579007727492306331637564005418062026462117902076533567518930406772563210014004609024 : Int) = (-16483263873046809165987025337755091573668853650419956257042874899358196475991640320884179465400928800893614321284531124692156093300566843748630957641554214322735 : Int) * 302233217543795255758619255960893554213079323945260067033561616500757565848377336497831653518562702867698492456346725180767802738049906701 * 8824174070469628979848065394372089133238133802621659895514185589281961701473568013288084115831102762233977327091940082515665319489643594691172957008182363815936 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P06LogY) * q11EdgeS004G001082P06LogP6) / ((1 : Rat) - (q11EdgeS004G001082P06LogY ^ 2))))) = N3.frac (-16483263873046809165987025337755091573668853650419956257042874899358196475991640320884179465400928800893614321284531124692156093300566843748630957641554214322735) (226487134475387143816100345122216954419778767600622603984864096791570350337821579007727492306331637564005418062026462117902076533567518930406772563210014004609024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (226487134475387143816100345122216954419778767600622603984864096791570350337821579007727492306331637564005418062026462117902076533567518930406772563210014004609024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1022333930561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (226487134475387143816100345122216954419778767600622603984864096791570350337821579007727492306331637564005418062026462117902076533567518930406772563210014004609024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16483263873046809165987025337755091573668853650419956257042874899358196475991640320884179465400928800893614321284531124692156093300566843748630957641554214322735 : Int) * 1022333930561 + (1 : Int) * 226487134475387143816100345122216954419778767600622603984864096791570350337821579007727492306331637564005418062026462117902076533567518930406772563210014004609024) * (226487134475387143816100345122216954419778767600622603984864096791570350337821579007727492306331637564005418062026462117902076533567518930406772563210014004609024 : Int) = (-16483263872825269874660654509603074443093000275225096956895899892275715003603945779308781550960263349923872644443207529617850063683398220656628209209059920904751 : Int) * 226487134475387143816100345122216954419778767600622603984864096791570350337821579007727492306331637564005418062026462117902076533567518930406772563210014004609024 * 1022333930561 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P06LogY) * q11EdgeS004G001082P06LogP6) / ((1 : Rat) - (q11EdgeS004G001082P06LogY ^ 2))))) + ((q11EdgeS004G001082P06LogUp - q11EdgeS004G001082P06LogDown) / q11EdgeS004G001082P06LogDown)) = N3.frac (-16483263872825269874660654509603074443093000275225096956895899892275715003603945779308781550960263349923872644443207529617850063683398220656628209209059920904751) (226487134475387143816100345122216954419778767600622603984864096791570350337821579007727492306331637564005418062026462117902076533567518930406772563210014004609024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G001082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (226487134475387143816100345122216954419778767600622603984864096791570350337821579007727492306331637564005418062026462117902076533567518930406772563210014004609024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (107997481572812625797319576798542477807893165397940923683578537364754843872938909057487245705762690336230000525487166460944212214263686623767267495732314112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16483263872825269874660654509603074443093000275225096956895899892275715003603945779308781550960263349923872644443207529617850063683398220656628209209059920904751 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 226487134475387143816100345122216954419778767600622603984864096791570350337821579007727492306331637564005418062026462117902076533567518930406772563210014004609024) * (107997481572812625797319576798542477807893165397940923683578537364754843872938909057487245705762690336230000525487166460944212214263686623767267495732314112000000000000000000000 : Int) = (66998317156739481383676799611250846815472387447228647195199369869135822091724438632522055070497756702824895680556843456722571872909372666914283607846510746793692227973572359941 : Int) * 226487134475387143816100345122216954419778767600622603984864096791570350337821579007727492306331637564005418062026462117902076533567518930406772563210014004609024 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P06LogY) * q11EdgeS004G001082P06LogP6) / ((1 : Rat) - (q11EdgeS004G001082P06LogY ^ 2))))) + ((q11EdgeS004G001082P06LogUp - q11EdgeS004G001082P06LogDown) / q11EdgeS004G001082P06LogDown)) + ((q11EdgeS004G001082P06LogK : Rat) * L2.hi)) = N3.frac (66998317156739481383676799611250846815472387447228647195199369869135822091724438632522055070497756702824895680556843456722571872909372666914283607846510746793692227973572359941) (107997481572812625797319576798542477807893165397940923683578537364754843872938909057487245705762690336230000525487166460944212214263686623767267495732314112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (323992444718437877391958730395627433423679496193822771050735612094264531618816727172461737117288071008690001576461499382832636642791059871301802487196942336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (682103209096 : Int) * 323992444718437877391958730395627433423679496193822771050735612094264531618816727172461737117288071008690001576461499382832636642791059871301802487196942336000000000000000000000 ≤ (200994951469901529399291704398710572572690136875913655520670930663082591456305958161805146538959355750625311069316145938251081384095533260125746497628725869698874193262133418737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124702131073504336828330940193637929713036963173374948063104888925105015753676335612484466767330325336459042403252370488429079897579334408702483945027750932287126698006688038912 rfl
  have hInt115 : (200994951469901529399291704398710572572690136875913655520670930663082591456305958161805146538959355750625311069316145938251081384095533260125746497628725869698874193262133418737 : Int) * 1099511627776 < ((682103209096 : Int)+1) * 323992444718437877391958730395627433423679496193822771050735612094264531618816727172461737117288071008690001576461499382832636642791059871301802487196942336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199290313644933540563627790201989503710642533020447822987630723169159515865140391559977270349957745672230959173209128894403556745211725462599318542169191403712873301993311961087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P06LogY) * q11EdgeS004G001082P06LogP6) / ((1 : Rat) - (q11EdgeS004G001082P06LogY ^ 2))))) + ((q11EdgeS004G001082P06LogK : Rat) * L2.lo))) = N3.frac (682103209096) 1099511627776 := root129_rdn_cert (682103209096 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (107997481572812625797319576798542477807893165397940923683578537364754843872938909057487245705762690336230000525487166460944212214263686623767267495732314112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((682103209098 : Int)-1) * 107997481572812625797319576798542477807893165397940923683578537364754843872938909057487245705762690336230000525487166460944212214263686623767267495732314112000000000000000000000 < (66998317156739481383676799611250846815472387447228647195199369869135822091724438632522055070497756702824895680556843456722571872909372666914283607846510746793692227973572359941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49720380301835101304813000504636630014416097058785440330215222097040714937854311735239202604662464105653680897974141985892534900319798222400869291790037564382627388450685321215 rfl
  have hInt119 : (66998317156739481383676799611250846815472387447228647195199369869135822091724438632522055070497756702824895680556843456722571872909372666914283607846510746793692227973572359941 : Int) * 1099511627776 ≤ (682103209098 : Int) * 107997481572812625797319576798542477807893165397940923683578537364754843872938909057487245705762690336230000525487166460944212214263686623767267495732314112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58277101270977524492506576293905847793477068339155483353363315267714128935084597322248043101100226230576319627513024475051677313943888401366398203942276547617372611549314678784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P06LogY) * q11EdgeS004G001082P06LogP6) / ((1 : Rat) - (q11EdgeS004G001082P06LogY ^ 2))))) + ((q11EdgeS004G001082P06LogUp - q11EdgeS004G001082P06LogDown) / q11EdgeS004G001082P06LogDown)) + ((q11EdgeS004G001082P06LogK : Rat) * L2.hi))) = N3.frac (682103209098) 1099511627776 := root129_rup_cert (682103209098 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G001082P06LogPositive.lo = N3.frac (85262901137) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G001082P06LogPositive.hi = N3.frac (341051604549) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (682103209096 : Int) * 137438953472 = (85262901137 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P06LogY) * q11EdgeS004G001082P06LogP6) / ((1 : Rat) - (q11EdgeS004G001082P06LogY ^ 2))))) + ((q11EdgeS004G001082P06LogK : Rat) * L2.lo))) = q11EdgeS004G001082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (682103209098 : Int) * 549755813888 = (341051604549 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G001082P06LogY * q11EdgeS004G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P06LogY) * q11EdgeS004G001082P06LogP6) / ((1 : Rat) - (q11EdgeS004G001082P06LogY ^ 2))))) + ((q11EdgeS004G001082P06LogUp - q11EdgeS004G001082P06LogDown) / q11EdgeS004G001082P06LogDown)) + ((q11EdgeS004G001082P06LogK : Rat) * L2.hi))) = q11EdgeS004G001082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G001082P06LogValue : QI := ⟨((85262901137 : Rat) / 137438953472), ((341051604549 : Rat) / 549755813888)⟩
theorem q11EdgeS004G001082P06LogValue_exact : logI q11EdgeS004G001082P06LogArgument = q11EdgeS004G001082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082P06LogArgument q11EdgeS004G001082P06LogK q11EdgeS004G001082P06LogPositive q11EdgeS004G001082P06LogValue q11EdgeS004G001082P06LogK_exact q11EdgeS004G001082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P06LogArgument = N3.frac (53003353118218547291494818717438000571437441) (28502332419199200701929519139095086025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt7 : (0 : Int) * 28502332419199200701929519139095086025000000 < (53003353118218547291494818717438000571437441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53003353118218547291494818717438000571437440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P06LogPositive.lo = N3.frac (85262901137) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G001082P06LogPositive.hi = N3.frac (341051604549) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G001082P06LogValue.lo = N3.frac (85262901137) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G001082P06LogValue.hi = N3.frac (341051604549) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (85262901137 : Int) * 137438953472 = (85262901137 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G001082P06LogPositive.lo = q11EdgeS004G001082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (341051604549 : Int) * 549755813888 = (341051604549 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G001082P06LogPositive.hi = q11EdgeS004G001082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082P06AtanMagnitude : Rat := ((2214120346657786219243 : Rat) / 993444788650000000000)
def q11EdgeS004G001082P06AtanReduced : Rat := ((993444788650000000000 : Rat) / 2214120346657786219243)
def q11EdgeS004G001082P06AtanRatio : Rat := ((-227230769357786219243 : Rat) / 5421685481965572438486)
def q11EdgeS004G001082P06AtanDown : Rat := ((-5760267585 : Rat) / 137438953472)
def q11EdgeS004G001082P06AtanUp : Rat := ((-46082140679 : Rat) / 1099511627776)
def q11EdgeS004G001082P06AtanIndex : Nat := 2
theorem q11EdgeS004G001082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082P06AtanArgument = q11EdgeS004G001082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082P06AtanArgument = N3.frac (2214120346657786219243) (993444788650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt5 : (0 : Int) * 993444788650000000000 ≤ (2214120346657786219243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2214120346657786219243 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082P06AtanMagnitude = N3.frac (2214120346657786219243) (993444788650000000000) := rfl
  have hInt8 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2214120346657786219243 : Int) * 993444788650000000000 = (2214120346657786219243 : Int) * 993444788650000000000 := rfl
  have hBridge11 : q11EdgeS004G001082P06AtanArgument = q11EdgeS004G001082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082P06AtanMagnitude = q11EdgeS004G001082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G001082P06AtanMagnitude = N3.frac (2214120346657786219243) (993444788650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt5 : (1 : Int) * 993444788650000000000 < (2214120346657786219243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1220675558007786219242 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G001082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2214120346657786219243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2214120346657786219243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 993444788650000000000 * (2214120346657786219243 : Int) = (993444788650000000000 : Int) * 1 * (2214120346657786219243 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G001082P06AtanMagnitude) = N3.frac (993444788650000000000) (2214120346657786219243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G001082P06AtanReduced = N3.frac (993444788650000000000) (2214120346657786219243) := rfl
  have hInt14 : (2214120346657786219243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2214120346657786219243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (993444788650000000000 : Int) * 2214120346657786219243 = (993444788650000000000 : Int) * 2214120346657786219243 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G001082P06AtanMagnitude) = q11EdgeS004G001082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G001082P06AtanIndex_exact : atIdx q11EdgeS004G001082P06AtanReduced = q11EdgeS004G001082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G001082P06AtanReduced = N3.frac (993444788650000000000) (2214120346657786219243) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2214120346657786219243 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2214120346657786219242 rfl
  have hInt12 : (1 : Int) * 2214120346657786219243 ≤ (993444788650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5733437962542213780757 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2214120346657786219243 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2214120346657786219242 rfl
  have hInt24 : (3 : Int) * 2214120346657786219243 ≤ (993444788650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1305197269226641342271 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2214120346657786219243 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2214120346657786219242 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (993444788650000000000 : Int) * 8 < (5 : Int) * 2214120346657786219243 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3123043424088931096214 rfl
  have hBridge37 : q11EdgeS004G001082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G001082P06AtanIndex]
theorem q11EdgeS004G001082P06AtanRatio_exact : (q11EdgeS004G001082P06AtanReduced - (q11EdgeS004G001082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082P06AtanReduced * ((q11EdgeS004G001082P06AtanIndex : Rat) / 4)) = q11EdgeS004G001082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G001082P06AtanReduced = N3.frac (993444788650000000000) (2214120346657786219243) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G001082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G001082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G001082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2214120346657786219243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4428240693315572438486 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((993444788650000000000 : Int) * 2 - (1 : Int) * 2214120346657786219243) * (4428240693315572438486 : Int) = (-227230769357786219243 : Int) * 2214120346657786219243 * 2 := rfl
  have hBridge16 : (q11EdgeS004G001082P06AtanReduced - ((q11EdgeS004G001082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-227230769357786219243) (4428240693315572438486) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2214120346657786219243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2214120346657786219243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (993444788650000000000 : Int) * (1 : Int) * (2214120346657786219243 : Int) = (496722394325000000000 : Int) * 2214120346657786219243 * 2 := rfl
  have hBridge22 : (q11EdgeS004G001082P06AtanReduced * ((q11EdgeS004G001082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (496722394325000000000) (2214120346657786219243) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2214120346657786219243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2214120346657786219243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2214120346657786219243 + (496722394325000000000 : Int) * 1) * (2214120346657786219243 : Int) = (2710842740982786219243 : Int) * 1 * 2214120346657786219243 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082P06AtanReduced * ((q11EdgeS004G001082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2710842740982786219243) (2214120346657786219243) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4428240693315572438486 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2214120346657786219243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5421685481965572438486 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2710842740982786219243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-227230769357786219243 : Int) * 2214120346657786219243 * (5421685481965572438486 : Int) = (-227230769357786219243 : Int) * 4428240693315572438486 * (2710842740982786219243 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082P06AtanReduced - ((q11EdgeS004G001082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P06AtanReduced * ((q11EdgeS004G001082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-227230769357786219243) (5421685481965572438486) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082P06AtanRatio = N3.frac (-227230769357786219243) (5421685481965572438486) := rfl
  have hInt35 : (5421685481965572438486 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5421685481965572438486 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-227230769357786219243 : Int) * 5421685481965572438486 = (-227230769357786219243 : Int) * 5421685481965572438486 := rfl
  have hBridge38 : ((q11EdgeS004G001082P06AtanReduced - ((q11EdgeS004G001082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P06AtanReduced * ((q11EdgeS004G001082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082P06AtanDown_exact : rdn q11EdgeS004G001082P06AtanRatio = q11EdgeS004G001082P06AtanDown := by
  have hBridge1 : q11EdgeS004G001082P06AtanRatio = N3.frac (-227230769357786219243) (5421685481965572438486) := rfl
  have hInt2 : 0 < (5421685481965572438486 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-46082140680 : Int) * 5421685481965572438486 ≤ (-227230769357786219243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5278763967350753716912 rfl
  have hInt4 : (-227230769357786219243 : Int) * 1099511627776 < ((-46082140680 : Int)+1) * 5421685481965572438486 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142921514614818721573 rfl
  have hBridge5 : (rdn q11EdgeS004G001082P06AtanRatio) = N3.frac (-46082140680) 1099511627776 := root129_rdn_cert (-46082140680 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P06AtanDown = N3.frac (-5760267585) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-46082140680 : Int) * 137438953472 = (-5760267585 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082P06AtanRatio) = q11EdgeS004G001082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082P06AtanUp_exact : rup q11EdgeS004G001082P06AtanRatio = q11EdgeS004G001082P06AtanUp := by
  have hBridge1 : q11EdgeS004G001082P06AtanRatio = N3.frac (-227230769357786219243) (5421685481965572438486) := rfl
  have hInt2 : 0 < (5421685481965572438486 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-46082140679 : Int)-1) * 5421685481965572438486 < (-227230769357786219243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5278763967350753716911 rfl
  have hInt4 : (-227230769357786219243 : Int) * 1099511627776 ≤ (-46082140679 : Int) * 5421685481965572438486 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142921514614818721574 rfl
  have hBridge5 : (rup q11EdgeS004G001082P06AtanRatio) = N3.frac (-46082140679) 1099511627776 := root129_rup_cert (-46082140679 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P06AtanUp = N3.frac (-46082140679) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-46082140679 : Int) * 1099511627776 = (-46082140679 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082P06AtanRatio) = q11EdgeS004G001082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082P06AtanH0 : Rat := ((185069573681282229016052250618068280695547804640586714253365382443081892126276875777543716749871428925435103690873 : Rat) / (77 * 2 ^ 370))
def q11EdgeS004G001082P06AtanH1 : Rat := ((9792916536003478306040730945059517958676778674384366370679281739057149343166276306283639317 : Rat) / (231 * 2 ^ 296))
def q11EdgeS004G001082P06AtanH2 : Rat := ((518328702216872946702223882794512726509178666609039930344449688797533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS004G001082P06AtanH3 : Rat := ((3919576535663331755057678757677315113151984391 : Rat) / (77 * 2 ^ 148))
def q11EdgeS004G001082P06AtanH4 : Rat := ((207485499102407173812599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G001082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P06AtanP1 : Rat := ((33180682650801732225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G001082P06AtanP2 : Rat := ((1100957701173215067556649567060603450625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G001082P06AtanP3 : Rat := ((36530528094584655104187987008413494383627853470562258890625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G001082P06AtanP4 : Rat := ((1212107859772610326141460648856029278763239606279638391851897036977656812890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G001082P06AtanP5 : Rat := ((40218566233657470325168287667990361948508725920203625974544839844525789131061261357041459462890625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G001082P06AtanP6 : Rat := ((1334479482869238792254021334527165407843601649677638973104589334581925176709383285786627571010100648497586855712890625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G001082P06AtanH6_exact : hsum (-q11EdgeS004G001082P06AtanDown ^ 2) 6 0 = q11EdgeS004G001082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G001082P06AtanDown = N3.frac (-5760267585) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5760267585 : Int) * (-5760267585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33180682650801732225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P06AtanDown ^ 2) = (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) := pow_two q11EdgeS004G001082P06AtanDown
  have hBridge8 : (q11EdgeS004G001082P06AtanDown ^ 2) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P06AtanDown ^ 2)) = N3.frac (-33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082P06AtanH5_exact : hsum (-q11EdgeS004G001082P06AtanDown ^ 2) 5 1 = q11EdgeS004G001082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G001082P06AtanDown = N3.frac (-5760267585) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5760267585 : Int) * (-5760267585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33180682650801732225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P06AtanDown ^ 2) = (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) := pow_two q11EdgeS004G001082P06AtanDown
  have hBridge8 : (q11EdgeS004G001082P06AtanDown ^ 2) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P06AtanDown ^ 2)) = N3.frac (-33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-33180682650801732225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH6)) = q11EdgeS004G001082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P06AtanDown ^ 2) 5 0 q11EdgeS004G001082P06AtanH6 q11EdgeS004G001082P06AtanH5 q11EdgeS004G001082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a8704db147ab8ab5 : q11EdgeS004G001082P06AtanH4 = N3.frac (207485499102407173812599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P06AtanH4_exact : hsum (-q11EdgeS004G001082P06AtanDown ^ 2) 4 2 = q11EdgeS004G001082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G001082P06AtanDown = N3.frac (-5760267585) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5760267585 : Int) * (-5760267585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33180682650801732225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P06AtanDown ^ 2) = (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) := pow_two q11EdgeS004G001082P06AtanDown
  have hBridge8 : (q11EdgeS004G001082P06AtanDown ^ 2) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P06AtanDown ^ 2)) = N3.frac (-33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P06AtanH4 = N3.frac (207485499102407173812599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a8704db147ab8ab5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-33180682650801732225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-33180682650801732225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH5) = N3.frac (-33180682650801732225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-33180682650801732225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207485499102407173812599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH5)) = N3.frac (207485499102407173812599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207485499102407173812599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207485499102407173812599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH5)) = q11EdgeS004G001082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P06AtanDown ^ 2) 4 1 q11EdgeS004G001082P06AtanH5 q11EdgeS004G001082P06AtanH4 q11EdgeS004G001082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_24afea3ddd1c7dff : q11EdgeS004G001082P06AtanH3 = N3.frac (3919576535663331755057678757677315113151984391) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P06AtanH3_exact : hsum (-q11EdgeS004G001082P06AtanDown ^ 2) 3 3 = q11EdgeS004G001082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G001082P06AtanDown = N3.frac (-5760267585) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5760267585 : Int) * (-5760267585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33180682650801732225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P06AtanDown ^ 2) = (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) := pow_two q11EdgeS004G001082P06AtanDown
  have hBridge8 : (q11EdgeS004G001082P06AtanDown ^ 2) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P06AtanDown ^ 2)) = N3.frac (-33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P06AtanH3 = N3.frac (3919576535663331755057678757677315113151984391) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_24afea3ddd1c7dff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P06AtanH4 = N3.frac (207485499102407173812599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a8704db147ab8ab5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-33180682650801732225 : Int) * (207485499102407173812599 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-764945611151131121801094044113787414366975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH4) = N3.frac (-764945611151131121801094044113787414366975) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-764945611151131121801094044113787414366975 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3919576535663331755057678757677315113151984391 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH4)) = N3.frac (3919576535663331755057678757677315113151984391) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3919576535663331755057678757677315113151984391 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3919576535663331755057678757677315113151984391 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH4)) = q11EdgeS004G001082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P06AtanDown ^ 2) 3 2 q11EdgeS004G001082P06AtanH4 q11EdgeS004G001082P06AtanH3 q11EdgeS004G001082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1a837fc44504f0ef : q11EdgeS004G001082P06AtanH2 = N3.frac (518328702216872946702223882794512726509178666609039930344449688797533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P06AtanH2_exact : hsum (-q11EdgeS004G001082P06AtanDown ^ 2) 2 4 = q11EdgeS004G001082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G001082P06AtanDown = N3.frac (-5760267585) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5760267585 : Int) * (-5760267585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33180682650801732225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P06AtanDown ^ 2) = (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) := pow_two q11EdgeS004G001082P06AtanDown
  have hBridge8 : (q11EdgeS004G001082P06AtanDown ^ 2) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P06AtanDown ^ 2)) = N3.frac (-33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P06AtanH2 = N3.frac (518328702216872946702223882794512726509178666609039930344449688797533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1a837fc44504f0ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P06AtanH3 = N3.frac (3919576535663331755057678757677315113151984391) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_24afea3ddd1c7dff
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-33180682650801732225 : Int) * (3919576535663331755057678757677315113151984391 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-130054225155373869023231526123032791667272704973217983358961699975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH3) = N3.frac (-130054225155373869023231526123032791667272704973217983358961699975) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-130054225155373869023231526123032791667272704973217983358961699975 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518328702216872946702223882794512726509178666609039930344449688797533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH3)) = N3.frac (518328702216872946702223882794512726509178666609039930344449688797533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518328702216872946702223882794512726509178666609039930344449688797533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518328702216872946702223882794512726509178666609039930344449688797533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH3)) = q11EdgeS004G001082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P06AtanDown ^ 2) 2 3 q11EdgeS004G001082P06AtanH3 q11EdgeS004G001082P06AtanH2 q11EdgeS004G001082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8e5812cce8ad144d : q11EdgeS004G001082P06AtanH1 = N3.frac (9792916536003478306040730945059517958676778674384366370679281739057149343166276306283639317) (((231 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P06AtanH1_exact : hsum (-q11EdgeS004G001082P06AtanDown ^ 2) 1 5 = q11EdgeS004G001082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G001082P06AtanDown = N3.frac (-5760267585) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5760267585 : Int) * (-5760267585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33180682650801732225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P06AtanDown ^ 2) = (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) := pow_two q11EdgeS004G001082P06AtanDown
  have hBridge8 : (q11EdgeS004G001082P06AtanDown ^ 2) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P06AtanDown ^ 2)) = N3.frac (-33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P06AtanH1 = N3.frac (9792916536003478306040730945059517958676778674384366370679281739057149343166276306283639317) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8e5812cce8ad144d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P06AtanH2 = N3.frac (518328702216872946702223882794512726509178666609039930344449688797533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1a837fc44504f0ef
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-33180682650801732225 : Int) * (518328702216872946702223882794512726509178666609039930344449688797533 : Int) * (((77 * 2 ^ 296 : Nat) : Int) : Int) = (-3439700035411994708721310136871480461137656710983945169048057820270220648260530741320185 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH2) = N3.frac (-3439700035411994708721310136871480461137656710983945169048057820270220648260530741320185) (((77 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 296 : Nat) : Int) + (-3439700035411994708721310136871480461137656710983945169048057820270220648260530741320185 : Int) * 3) * (((231 * 2 ^ 296 : Nat) : Int) : Int) = (9792916536003478306040730945059517958676778674384366370679281739057149343166276306283639317 : Int) * 3 * ((77 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH2)) = N3.frac (9792916536003478306040730945059517958676778674384366370679281739057149343166276306283639317) (((231 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (9792916536003478306040730945059517958676778674384366370679281739057149343166276306283639317 : Int) * ((231 * 2 ^ 296 : Nat) : Int) = (9792916536003478306040730945059517958676778674384366370679281739057149343166276306283639317 : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH2)) = q11EdgeS004G001082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P06AtanDown ^ 2) 1 4 q11EdgeS004G001082P06AtanH2 q11EdgeS004G001082P06AtanH1 q11EdgeS004G001082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5159c96e951b95cb : q11EdgeS004G001082P06AtanH0 = N3.frac (185069573681282229016052250618068280695547804640586714253365382443081892126276875777543716749871428925435103690873) (((77 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P06AtanH0_exact : hsum (-q11EdgeS004G001082P06AtanDown ^ 2) 0 6 = q11EdgeS004G001082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G001082P06AtanDown = N3.frac (-5760267585) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5760267585 : Int) * (-5760267585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33180682650801732225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P06AtanDown ^ 2) = (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) := pow_two q11EdgeS004G001082P06AtanDown
  have hBridge8 : (q11EdgeS004G001082P06AtanDown ^ 2) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P06AtanDown ^ 2)) = N3.frac (-33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P06AtanH0 = N3.frac (185069573681282229016052250618068280695547804640586714253365382443081892126276875777543716749871428925435103690873) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5159c96e951b95cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P06AtanH1 = N3.frac (9792916536003478306040730945059517958676778674384366370679281739057149343166276306283639317) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8e5812cce8ad144d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-33180682650801732225 : Int) * (9792916536003478306040730945059517958676778674384366370679281739057149343166276306283639317 : Int) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (-108311885268973336577515477577365238970012975736490912163096080289725085959770772682021874770813771226905296775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH1) = N3.frac (-108311885268973336577515477577365238970012975736490912163096080289725085959770772682021874770813771226905296775) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 370 : Nat) : Int) + (-108311885268973336577515477577365238970012975736490912163096080289725085959770772682021874770813771226905296775 : Int) * 1) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (185069573681282229016052250618068280695547804640586714253365382443081892126276875777543716749871428925435103690873 : Int) * 1 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH1)) = N3.frac (185069573681282229016052250618068280695547804640586714253365382443081892126276875777543716749871428925435103690873) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (185069573681282229016052250618068280695547804640586714253365382443081892126276875777543716749871428925435103690873 : Int) * ((77 * 2 ^ 370 : Nat) : Int) = (185069573681282229016052250618068280695547804640586714253365382443081892126276875777543716749871428925435103690873 : Int) * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P06AtanDown ^ 2)) * q11EdgeS004G001082P06AtanH1)) = q11EdgeS004G001082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P06AtanDown ^ 2) 0 5 q11EdgeS004G001082P06AtanH1 q11EdgeS004G001082P06AtanH0 q11EdgeS004G001082P06AtanH1_exact hBridge33
theorem q11EdgeS004G001082P06AtanP0_exact : (q11EdgeS004G001082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G001082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e376241175681ab3 : q11EdgeS004G001082P06AtanP1 = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P06AtanP1_exact : (q11EdgeS004G001082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G001082P06AtanP1 = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e376241175681ab3
  have hBridge2 : q11EdgeS004G001082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P06AtanDown = N3.frac (-5760267585) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5760267585 : Int) * (-5760267585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33180682650801732225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P06AtanDown ^ 2) = (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) := pow_two q11EdgeS004G001082P06AtanDown
  have hBridge10 : (q11EdgeS004G001082P06AtanDown ^ 2) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (33180682650801732225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33180682650801732225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P06AtanP0 * (q11EdgeS004G001082P06AtanDown ^ 2)) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33180682650801732225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (33180682650801732225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P06AtanP0 * (q11EdgeS004G001082P06AtanDown ^ 2)) = q11EdgeS004G001082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P06AtanDown ^ 2) 0 q11EdgeS004G001082P06AtanP0 q11EdgeS004G001082P06AtanP1 q11EdgeS004G001082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_872899b86a5bf16c : q11EdgeS004G001082P06AtanP2 = N3.frac (1100957701173215067556649567060603450625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P06AtanP2_exact : (q11EdgeS004G001082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G001082P06AtanP2 = N3.frac (1100957701173215067556649567060603450625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_872899b86a5bf16c
  have hBridge2 : q11EdgeS004G001082P06AtanP1 = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e376241175681ab3
  have hBridge3 : q11EdgeS004G001082P06AtanDown = N3.frac (-5760267585) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5760267585 : Int) * (-5760267585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33180682650801732225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P06AtanDown ^ 2) = (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) := pow_two q11EdgeS004G001082P06AtanDown
  have hBridge10 : (q11EdgeS004G001082P06AtanDown ^ 2) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33180682650801732225 : Int) * (33180682650801732225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1100957701173215067556649567060603450625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P06AtanP1 * (q11EdgeS004G001082P06AtanDown ^ 2)) = N3.frac (1100957701173215067556649567060603450625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1100957701173215067556649567060603450625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1100957701173215067556649567060603450625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P06AtanP1 * (q11EdgeS004G001082P06AtanDown ^ 2)) = q11EdgeS004G001082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P06AtanDown ^ 2) 1 q11EdgeS004G001082P06AtanP1 q11EdgeS004G001082P06AtanP2 q11EdgeS004G001082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_127e90981e49bc8a : q11EdgeS004G001082P06AtanP3 = N3.frac (36530528094584655104187987008413494383627853470562258890625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P06AtanP3_exact : (q11EdgeS004G001082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G001082P06AtanP3 = N3.frac (36530528094584655104187987008413494383627853470562258890625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_127e90981e49bc8a
  have hBridge2 : q11EdgeS004G001082P06AtanP2 = N3.frac (1100957701173215067556649567060603450625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_872899b86a5bf16c
  have hBridge3 : q11EdgeS004G001082P06AtanDown = N3.frac (-5760267585) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5760267585 : Int) * (-5760267585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33180682650801732225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P06AtanDown ^ 2) = (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) := pow_two q11EdgeS004G001082P06AtanDown
  have hBridge10 : (q11EdgeS004G001082P06AtanDown ^ 2) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1100957701173215067556649567060603450625 : Int) * (33180682650801732225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (36530528094584655104187987008413494383627853470562258890625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P06AtanP2 * (q11EdgeS004G001082P06AtanDown ^ 2)) = N3.frac (36530528094584655104187987008413494383627853470562258890625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36530528094584655104187987008413494383627853470562258890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (36530528094584655104187987008413494383627853470562258890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P06AtanP2 * (q11EdgeS004G001082P06AtanDown ^ 2)) = q11EdgeS004G001082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P06AtanDown ^ 2) 2 q11EdgeS004G001082P06AtanP2 q11EdgeS004G001082P06AtanP3 q11EdgeS004G001082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7e7682719fb1a315 : q11EdgeS004G001082P06AtanP4 = N3.frac (1212107859772610326141460648856029278763239606279638391851897036977656812890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P06AtanP4_exact : (q11EdgeS004G001082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G001082P06AtanP4 = N3.frac (1212107859772610326141460648856029278763239606279638391851897036977656812890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7e7682719fb1a315
  have hBridge2 : q11EdgeS004G001082P06AtanP3 = N3.frac (36530528094584655104187987008413494383627853470562258890625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_127e90981e49bc8a
  have hBridge3 : q11EdgeS004G001082P06AtanDown = N3.frac (-5760267585) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5760267585 : Int) * (-5760267585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33180682650801732225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P06AtanDown ^ 2) = (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) := pow_two q11EdgeS004G001082P06AtanDown
  have hBridge10 : (q11EdgeS004G001082P06AtanDown ^ 2) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36530528094584655104187987008413494383627853470562258890625 : Int) * (33180682650801732225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1212107859772610326141460648856029278763239606279638391851897036977656812890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P06AtanP3 * (q11EdgeS004G001082P06AtanDown ^ 2)) = N3.frac (1212107859772610326141460648856029278763239606279638391851897036977656812890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1212107859772610326141460648856029278763239606279638391851897036977656812890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1212107859772610326141460648856029278763239606279638391851897036977656812890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P06AtanP3 * (q11EdgeS004G001082P06AtanDown ^ 2)) = q11EdgeS004G001082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P06AtanDown ^ 2) 3 q11EdgeS004G001082P06AtanP3 q11EdgeS004G001082P06AtanP4 q11EdgeS004G001082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ecac3481ed77f3d8 : q11EdgeS004G001082P06AtanP5 = N3.frac (40218566233657470325168287667990361948508725920203625974544839844525789131061261357041459462890625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P06AtanP5_exact : (q11EdgeS004G001082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G001082P06AtanP5 = N3.frac (40218566233657470325168287667990361948508725920203625974544839844525789131061261357041459462890625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ecac3481ed77f3d8
  have hBridge2 : q11EdgeS004G001082P06AtanP4 = N3.frac (1212107859772610326141460648856029278763239606279638391851897036977656812890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7e7682719fb1a315
  have hBridge3 : q11EdgeS004G001082P06AtanDown = N3.frac (-5760267585) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5760267585 : Int) * (-5760267585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33180682650801732225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P06AtanDown ^ 2) = (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) := pow_two q11EdgeS004G001082P06AtanDown
  have hBridge10 : (q11EdgeS004G001082P06AtanDown ^ 2) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1212107859772610326141460648856029278763239606279638391851897036977656812890625 : Int) * (33180682650801732225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (40218566233657470325168287667990361948508725920203625974544839844525789131061261357041459462890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P06AtanP4 * (q11EdgeS004G001082P06AtanDown ^ 2)) = N3.frac (40218566233657470325168287667990361948508725920203625974544839844525789131061261357041459462890625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40218566233657470325168287667990361948508725920203625974544839844525789131061261357041459462890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (40218566233657470325168287667990361948508725920203625974544839844525789131061261357041459462890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P06AtanP4 * (q11EdgeS004G001082P06AtanDown ^ 2)) = q11EdgeS004G001082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P06AtanDown ^ 2) 4 q11EdgeS004G001082P06AtanP4 q11EdgeS004G001082P06AtanP5 q11EdgeS004G001082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_080d85ee2b71d0f7 : q11EdgeS004G001082P06AtanP6 = N3.frac (1334479482869238792254021334527165407843601649677638973104589334581925176709383285786627571010100648497586855712890625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P06AtanP6_exact : (q11EdgeS004G001082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G001082P06AtanP6 = N3.frac (1334479482869238792254021334527165407843601649677638973104589334581925176709383285786627571010100648497586855712890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_080d85ee2b71d0f7
  have hBridge2 : q11EdgeS004G001082P06AtanP5 = N3.frac (40218566233657470325168287667990361948508725920203625974544839844525789131061261357041459462890625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ecac3481ed77f3d8
  have hBridge3 : q11EdgeS004G001082P06AtanDown = N3.frac (-5760267585) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5760267585 : Int) * (-5760267585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33180682650801732225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P06AtanDown ^ 2) = (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanDown) := pow_two q11EdgeS004G001082P06AtanDown
  have hBridge10 : (q11EdgeS004G001082P06AtanDown ^ 2) = N3.frac (33180682650801732225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40218566233657470325168287667990361948508725920203625974544839844525789131061261357041459462890625 : Int) * (33180682650801732225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1334479482869238792254021334527165407843601649677638973104589334581925176709383285786627571010100648497586855712890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P06AtanP5 * (q11EdgeS004G001082P06AtanDown ^ 2)) = N3.frac (1334479482869238792254021334527165407843601649677638973104589334581925176709383285786627571010100648497586855712890625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1334479482869238792254021334527165407843601649677638973104589334581925176709383285786627571010100648497586855712890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1334479482869238792254021334527165407843601649677638973104589334581925176709383285786627571010100648497586855712890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P06AtanP5 * (q11EdgeS004G001082P06AtanDown ^ 2)) = q11EdgeS004G001082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P06AtanDown ^ 2) 5 q11EdgeS004G001082P06AtanP5 q11EdgeS004G001082P06AtanP6 q11EdgeS004G001082P06AtanP5_exact hBridge19
def q11EdgeS004G001082P06AtanSeries : QI := ⟨((-261782562411481862093122668834446450156417130230965757341123597601949052206132794981565522426101258105264990208030117585242458415585671575795865485 : Rat) / (1001 * 2 ^ 481)), ((-261782562405797754948238008738234633983653190177911377474463842410897021562366826954477814395492948659524699415688372066261663530469292950461933683 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS004G001082P06AtanShifted : QI := ⟨((1256892548848397537329861447312328798424714592263801791227681673658455835095702029714654030145480438535347106612263895159268912047377708363157131000106999692468239 : Rat) / (477313995361328125 * 2 ^ 481)), ((251378509770221586166146087136067332925222106390220332421062805743107345044174928978004820907533652577638759511642199392918957313461655667646629547161705948471293 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS004G001082P06AtanPositive : QI := ⟨((684850201771844560481483020549891144457435704339000054139831222784398669065869448883150241418620759986922335903600992976405900188985356085483651479121620978278403 : Rat) / (95462799072265625 * 2 ^ 481)), ((3424251008861933195923184633848111191636143063119432020773214606621017385602959343789619993598474576146648483575288562387862476323796178057897141561305017124315121 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G001082P06AtanValue : QI := ⟨((1263378075793 : Rat) / 1099511627776), ((1263378075795 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2e6fa275f7d31327 : q11EdgeS004G001082P06AtanSeries.lo = N3.frac (-261782562411481862093122668834446450156417130230965757341123597601949052206132794981565522426101258105264990208030117585242458415585671575795865485) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d34c6a3fc4a86de : q11EdgeS004G001082P06AtanSeries.hi = N3.frac (-261782562405797754948238008738234633983653190177911377474463842410897021562366826954477814395492948659524699415688372066261663530469292950461933683) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P06AtanSeries_exact : atser q11EdgeS004G001082P06AtanRatio = q11EdgeS004G001082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082P06AtanRatio q11EdgeS004G001082P06AtanDown q11EdgeS004G001082P06AtanUp q11EdgeS004G001082P06AtanH0 q11EdgeS004G001082P06AtanP6 q11EdgeS004G001082P06AtanSeries
    q11EdgeS004G001082P06AtanDown_exact q11EdgeS004G001082P06AtanUp_exact q11EdgeS004G001082P06AtanH0_exact q11EdgeS004G001082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P06AtanDown = N3.frac (-5760267585) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G001082P06AtanUp = N3.frac (-46082140679) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G001082P06AtanH0 = N3.frac (185069573681282229016052250618068280695547804640586714253365382443081892126276875777543716749871428925435103690873) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5159c96e951b95cb
  have hBridge7 : q11EdgeS004G001082P06AtanP6 = N3.frac (1334479482869238792254021334527165407843601649677638973104589334581925176709383285786627571010100648497586855712890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_080d85ee2b71d0f7
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-5760267585 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5760267584 rfl
  have hBridge11 : q11EdgeS004G001082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-5760267585 : Int) * (185069573681282229016052250618068280695547804640586714253365382443081892126276875777543716749871428925435103690873 : Int) * (((77 * 2 ^ 407 : Nat) : Int) : Int) = (-1066050266246059145037712223901554932607245272889084225495318089648012730715459414276456742514705944956815209811649602251705 : Int) * 137438953472 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanH0) = N3.frac (-1066050266246059145037712223901554932607245272889084225495318089648012730715459414276456742514705944956815209811649602251705) (((77 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G001082P06AtanDown) = N3.frac (5760267585) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5760267585) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5760267585 : Int) * (1334479482869238792254021334527165407843601649677638973104589334581925176709383285786627571010100648497586855712890625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (7686958908019239008645388179175272200734803332290629476107052758728983122294457506457502023756768473128128515685035933837890625 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G001082P06AtanDown) * q11EdgeS004G001082P06AtanP6) = N3.frac (7686958908019239008645388179175272200734803332290629476107052758728983122294457506457502023756768473128128515685035933837890625) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7686958908019239008645388179175272200734803332290629476107052758728983122294457506457502023756768473128128515685035933837890625 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (7686958908019239008645388179175272200734803332290629476107052758728983122294457506457502023756768473128128515685035933837890625 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G001082P06AtanDown) * q11EdgeS004G001082P06AtanP6) / (13 : Rat)) = N3.frac (7686958908019239008645388179175272200734803332290629476107052758728983122294457506457502023756768473128128515685035933837890625) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-1066050266246059145037712223901554932607245272889084225495318089648012730715459414276456742514705944956815209811649602251705 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (7686958908019239008645388179175272200734803332290629476107052758728983122294457506457502023756768473128128515685035933837890625 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (-261782562411481862093122668834446450156417130230965757341123597601949052206132794981565522426101258105264990208030117585242458415585671575795865485 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanH0) - (((-q11EdgeS004G001082P06AtanDown) * q11EdgeS004G001082P06AtanP6) / (13 : Rat))) = N3.frac (-261782562411481862093122668834446450156417130230965757341123597601949052206132794981565522426101258105264990208030117585242458415585671575795865485) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-1066050266246059145037712223901554932607245272889084225495318089648012730715459414276456742514705944956815209811649602251705 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (7686958908019239008645388179175272200734803332290629476107052758728983122294457506457502023756768473128128515685035933837890625 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (-261782562411481860909330996999483642825027350637973838427963884429192112885646670137302121592754802110809678549487772723510667000090137764760709235 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanH0) + (((-q11EdgeS004G001082P06AtanDown) * q11EdgeS004G001082P06AtanP6) / (13 : Rat))) = N3.frac (-261782562411481860909330996999483642825027350637973838427963884429192112885646670137302121592754802110809678549487772723510667000090137764760709235) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-46082140679 : Int) * 137438953472 - (-5760267585 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G001082P06AtanUp - q11EdgeS004G001082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-261782562411481860909330996999483642825027350637973838427963884429192112885646670137302121592754802110809678549487772723510667000090137764760709235 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 481 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (-261782562405797754948238008738234633983653190177911377474463842410897021562366826954477814395492948659524699415688372066261663530469292950461933683 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanH0) + (((-q11EdgeS004G001082P06AtanDown) * q11EdgeS004G001082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P06AtanUp - q11EdgeS004G001082P06AtanDown)) = N3.frac (-261782562405797754948238008738234633983653190177911377474463842410897021562366826954477814395492948659524699415688372066261663530469292950461933683) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G001082P06AtanSeries.lo = N3.frac (-261782562411481862093122668834446450156417130230965757341123597601949052206132794981565522426101258105264990208030117585242458415585671575795865485) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2e6fa275f7d31327
  have hBridge53 : q11EdgeS004G001082P06AtanSeries.hi = N3.frac (-261782562405797754948238008738234633983653190177911377474463842410897021562366826954477814395492948659524699415688372066261663530469292950461933683) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8d34c6a3fc4a86de
  have hInt54 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-261782562411481862093122668834446450156417130230965757341123597601949052206132794981565522426101258105264990208030117585242458415585671575795865485 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (-261782562411481862093122668834446450156417130230965757341123597601949052206132794981565522426101258105264990208030117585242458415585671575795865485 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanH0) - (((-q11EdgeS004G001082P06AtanDown) * q11EdgeS004G001082P06AtanP6) / (13 : Rat))) = q11EdgeS004G001082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-261782562405797754948238008738234633983653190177911377474463842410897021562366826954477814395492948659524699415688372066261663530469292950461933683 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (-261782562405797754948238008738234633983653190177911377474463842410897021562366826954477814395492948659524699415688372066261663530469292950461933683 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G001082P06AtanDown * q11EdgeS004G001082P06AtanH0) + (((-q11EdgeS004G001082P06AtanDown) * q11EdgeS004G001082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P06AtanUp - q11EdgeS004G001082P06AtanDown)) = q11EdgeS004G001082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1e0d2a6d55cc3033 : q11EdgeS004G001082P06AtanShifted.lo = N3.frac (1256892548848397537329861447312328798424714592263801791227681673658455835095702029714654030145480438535347106612263895159268912047377708363157131000106999692468239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8da48eebf87dab2 : q11EdgeS004G001082P06AtanShifted.hi = N3.frac (251378509770221586166146087136067332925222106390220332421062805743107345044174928978004820907533652577638759511642199392918957313461655667646629547161705948471293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P06AtanShifted_exact : atanS q11EdgeS004G001082P06AtanReduced = q11EdgeS004G001082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082P06AtanReduced q11EdgeS004G001082P06AtanRatio q11EdgeS004G001082P06AtanIndex q11EdgeS004G001082P06AtanSeries q11EdgeS004G001082P06AtanShifted
    q11EdgeS004G001082P06AtanIndex_exact q11EdgeS004G001082P06AtanRatio_exact q11EdgeS004G001082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G001082P06AtanSeries.lo = N3.frac (-261782562411481862093122668834446450156417130230965757341123597601949052206132794981565522426101258105264990208030117585242458415585671575795865485) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2e6fa275f7d31327
  have hBridge9 : q11EdgeS004G001082P06AtanSeries.hi = N3.frac (-261782562405797754948238008738234633983653190177911377474463842410897021562366826954477814395492948659524699415688372066261663530469292950461933683) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8d34c6a3fc4a86de
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (-261782562411481862093122668834446450156417130230965757341123597601949052206132794981565522426101258105264990208030117585242458415585671575795865485 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1256892548848397537329861447312328798424714592263801791227681673658455835095702029714654030145480438535347106612263895159268912047377708363157131000106999692468239 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G001082P06AtanSeries.lo) = N3.frac (1256892548848397537329861447312328798424714592263801791227681673658455835095702029714654030145480438535347106612263895159268912047377708363157131000106999692468239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (-261782562405797754948238008738234633983653190177911377474463842410897021562366826954477814395492948659524699415688372066261663530469292950461933683 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (251378509770221586166146087136067332925222106390220332421062805743107345044174928978004820907533652577638759511642199392918957313461655667646629547161705948471293 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G001082P06AtanSeries.hi) = N3.frac (251378509770221586166146087136067332925222106390220332421062805743107345044174928978004820907533652577638759511642199392918957313461655667646629547161705948471293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G001082P06AtanShifted.lo = N3.frac (1256892548848397537329861447312328798424714592263801791227681673658455835095702029714654030145480438535347106612263895159268912047377708363157131000106999692468239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1e0d2a6d55cc3033
  have hBridge21 : q11EdgeS004G001082P06AtanShifted.hi = N3.frac (251378509770221586166146087136067332925222106390220332421062805743107345044174928978004820907533652577638759511642199392918957313461655667646629547161705948471293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d8da48eebf87dab2
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1256892548848397537329861447312328798424714592263801791227681673658455835095702029714654030145480438535347106612263895159268912047377708363157131000106999692468239 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1256892548848397537329861447312328798424714592263801791227681673658455835095702029714654030145480438535347106612263895159268912047377708363157131000106999692468239 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G001082P06AtanSeries.lo) = q11EdgeS004G001082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (251378509770221586166146087136067332925222106390220332421062805743107345044174928978004820907533652577638759511642199392918957313461655667646629547161705948471293 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (251378509770221586166146087136067332925222106390220332421062805743107345044174928978004820907533652577638759511642199392918957313461655667646629547161705948471293 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G001082P06AtanSeries.hi) = q11EdgeS004G001082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G001082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2eedd82f0638c8a0 : q11EdgeS004G001082P06AtanPositive.lo = N3.frac (684850201771844560481483020549891144457435704339000054139831222784398669065869448883150241418620759986922335903600992976405900188985356085483651479121620978278403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_836eb01ecc96c602 : q11EdgeS004G001082P06AtanPositive.hi = N3.frac (3424251008861933195923184633848111191636143063119432020773214606621017385602959343789619993598474576146648483575288562387862476323796178057897141561305017124315121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P06AtanPositive_exact : atanP q11EdgeS004G001082P06AtanMagnitude = q11EdgeS004G001082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082P06AtanMagnitude q11EdgeS004G001082P06AtanReduced q11EdgeS004G001082P06AtanShifted q11EdgeS004G001082P06AtanPositive
    q11EdgeS004G001082P06AtanReduced_exact q11EdgeS004G001082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P06AtanMagnitude = N3.frac (2214120346657786219243) (993444788650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt7 : (1 : Int) * 993444788650000000000 < (2214120346657786219243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1220675558007786219242 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G001082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G001082P06AtanShifted.lo = N3.frac (1256892548848397537329861447312328798424714592263801791227681673658455835095702029714654030145480438535347106612263895159268912047377708363157131000106999692468239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1e0d2a6d55cc3033
  have hBridge24 : q11EdgeS004G001082P06AtanShifted.hi = N3.frac (251378509770221586166146087136067332925222106390220332421062805743107345044174928978004820907533652577638759511642199392918957313461655667646629547161705948471293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d8da48eebf87dab2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) - (251378509770221586166146087136067332925222106390220332421062805743107345044174928978004820907533652577638759511642199392918957313461655667646629547161705948471293 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (684850201771844560481483020549891144457435704339000054139831222784398669065869448883150241418620759986922335903600992976405900188985356085483651479121620978278403 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P06AtanShifted.hi) = N3.frac (684850201771844560481483020549891144457435704339000054139831222784398669065869448883150241418620759986922335903600992976405900188985356085483651479121620978278403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (1256892548848397537329861447312328798424714592263801791227681673658455835095702029714654030145480438535347106612263895159268912047377708363157131000106999692468239 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3424251008861933195923184633848111191636143063119432020773214606621017385602959343789619993598474576146648483575288562387862476323796178057897141561305017124315121 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P06AtanShifted.lo) = N3.frac (3424251008861933195923184633848111191636143063119432020773214606621017385602959343789619993598474576146648483575288562387862476323796178057897141561305017124315121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G001082P06AtanPositive.lo = N3.frac (684850201771844560481483020549891144457435704339000054139831222784398669065869448883150241418620759986922335903600992976405900188985356085483651479121620978278403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2eedd82f0638c8a0
  have hBridge46 : q11EdgeS004G001082P06AtanPositive.hi = N3.frac (3424251008861933195923184633848111191636143063119432020773214606621017385602959343789619993598474576146648483575288562387862476323796178057897141561305017124315121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_836eb01ecc96c602
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (684850201771844560481483020549891144457435704339000054139831222784398669065869448883150241418620759986922335903600992976405900188985356085483651479121620978278403 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (684850201771844560481483020549891144457435704339000054139831222784398669065869448883150241418620759986922335903600992976405900188985356085483651479121620978278403 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P06AtanShifted.hi) = q11EdgeS004G001082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (3424251008861933195923184633848111191636143063119432020773214606621017385602959343789619993598474576146648483575288562387862476323796178057897141561305017124315121 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3424251008861933195923184633848111191636143063119432020773214606621017385602959343789619993598474576146648483575288562387862476323796178057897141561305017124315121 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P06AtanShifted.lo) = q11EdgeS004G001082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G001082P06AtanValue_exact : atanI q11EdgeS004G001082P06AtanArgument = q11EdgeS004G001082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082P06AtanArgument q11EdgeS004G001082P06AtanMagnitude q11EdgeS004G001082P06AtanPositive q11EdgeS004G001082P06AtanValue
    q11EdgeS004G001082P06AtanMagnitude_exact q11EdgeS004G001082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P06AtanArgument = N3.frac (2214120346657786219243) (993444788650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt7 : (0 : Int) * 993444788650000000000 ≤ (2214120346657786219243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2214120346657786219243 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P06AtanPositive.lo = N3.frac (684850201771844560481483020549891144457435704339000054139831222784398669065869448883150241418620759986922335903600992976405900188985356085483651479121620978278403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2eedd82f0638c8a0
  have hBridge10 : q11EdgeS004G001082P06AtanPositive.hi = N3.frac (3424251008861933195923184633848111191636143063119432020773214606621017385602959343789619993598474576146648483575288562387862476323796178057897141561305017124315121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_836eb01ecc96c602
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1263378075793 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (684850201771844560481483020549891144457435704339000054139831222784398669065869448883150241418620759986922335903600992976405900188985356085483651479121620978278403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 205141927338266666466841347643457363470877886143640545393408964272513168806267722142194744356038121896031320372861121992391964247420105938889960502596420635721728 rfl
  have hInt13 : (684850201771844560481483020549891144457435704339000054139831222784398669065869448883150241418620759986922335903600992976405900188985356085483651479121620978278403 : Int) * 1099511627776 < ((1263378075793 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 390879781887637459435902721841817804386167619534085460544170403667435315721050352225409780097421706124252713984691984223722732952395181382505239497403579364278271 rfl
  have hBridge14 : (rdn q11EdgeS004G001082P06AtanPositive.lo) = N3.frac (1263378075793) 1099511627776 := root129_rdn_cert (1263378075793 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1263378075795 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (3424251008861933195923184633848111191636143063119432020773214606621017385602959343789619993598474576146648483575288562387862476323796178057897141561305017124315121 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1025710276999085366367415139676188899751497122074034555420082149458243223165888088030995818830097222823385872580168492479408038438459372509037473191273239880400895 rfl
  have hInt17 : (3424251008861933195923184633848111191636143063119432020773214606621017385602959343789619993598474576146648483575288562387862476323796178057897141561305017124315121 : Int) * 1099511627776 ≤ (1263378075795 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1954398269130435263146305207750186939533730406314595474267814690241499199470702283807026803437201917278034299207597038601165447560617064097938526808726760119599104 rfl
  have hBridge18 : (rup q11EdgeS004G001082P06AtanPositive.hi) = N3.frac (1263378075795) 1099511627776 := root129_rup_cert (1263378075795 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082P06AtanValue.lo = N3.frac (1263378075793) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G001082P06AtanValue.hi = N3.frac (1263378075795) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1263378075793 : Int) * 1099511627776 = (1263378075793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082P06AtanPositive.lo) = q11EdgeS004G001082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1263378075795 : Int) * 1099511627776 = (1263378075795 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082P06AtanPositive.hi) = q11EdgeS004G001082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082P06 : EV := ⟨⟨((-238384342215 : Rat) / 1099511627776), ((-59596085553 : Rat) / 274877906944)⟩, ⟨((85262901137 : Rat) / 274877906944), ((341051604549 : Rat) / 1099511627776)⟩, ⟨((1263378075793 : Rat) / 1099511627776), ((1263378075795 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G001082P06AtU_exact : edge q11EdgeS004G001082P06U q11EdgeS004G001082Y = q11EdgeS004G001082P06 := by
  refine q11Edge082_exact q11EdgeS004G001082P06U q11EdgeS004G001082Y q11EdgeS004G001082P06LogArgument q11EdgeS004G001082P06AtanArgument q11EdgeS004G001082P06LogValue q11EdgeS004G001082P06AtanValue q11EdgeS004G001082P06
    q11EdgeS004G001082P06LogArgument_exact q11EdgeS004G001082P06AtanArgument_exact q11EdgeS004G001082P06LogValue_exact q11EdgeS004G001082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P06U = N3.frac (6642361039973358657729) (5338757572619232605000) := rfl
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
  have hInt18 : (0 : Int) * 5338757572619232605000 ≤ (6642361039973358657729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6642361039973358657729 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082P06LogValue.lo = N3.frac (85262901137) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G001082P06LogValue.hi = N3.frac (341051604549) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (85262901137 : Int) * (274877906944 : Int) = (85262901137 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P06LogValue.lo) = N3.frac (85262901137) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (341051604549 : Int) * (1099511627776 : Int) = (341051604549 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P06LogValue.hi) = N3.frac (341051604549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082P06AtanValue.lo = N3.frac (1263378075793) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G001082P06AtanValue.hi = N3.frac (1263378075795) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((85262901137 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-189615005807 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P06LogValue.lo) - (1 : Rat)) = N3.frac (-189615005807) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1467506507243004742341880709120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6642361039973358657729 : Int) * (-189615005807 : Int) * (1467506507243004742341880709120000 : Int) = (-1259491327166738961010578060432303 : Int) * 5338757572619232605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1259491327166738961010578060432303) (1467506507243004742341880709120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (1263378075793 : Int) * (9171915670268779639636754432 : Int) = (5883264213240096403825546875 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082P06AtanValue.lo) = N3.frac (5883264213240096403825546875) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1467506507243004742341880709120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1467506507243004742341880709120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1259491327166738961010578060432303 : Int) * 9171915670268779639636754432 + (5883264213240096403825546875 : Int) * 1467506507243004742341880709120000) * (1467506507243004742341880709120000 : Int) = (-318169053048323536398490560432303 : Int) * 1467506507243004742341880709120000 * 9171915670268779639636754432 := rfl
  have hBridge57 : ((q11EdgeS004G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P06AtanValue.lo)) = N3.frac (-318169053048323536398490560432303) (1467506507243004742341880709120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((341051604549 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-758460023227 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P06LogValue.hi) - (1 : Rat)) = N3.frac (-758460023227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5870026028972018969367522836480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6642361039973358657729 : Int) * (-758460023227 : Int) * (5870026028972018969367522836480000 : Int) = (-5037965308660313483002338883071483 : Int) * 5338757572619232605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P06LogValue.hi) - (1 : Rat))) = N3.frac (-5037965308660313483002338883071483) (5870026028972018969367522836480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (1263378075795 : Int) * (9171915670268779639636754432 : Int) = (5883264213249409948719140625 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082P06AtanValue.hi) = N3.frac (5883264213249409948719140625) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5870026028972018969367522836480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5870026028972018969367522836480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5037965308660313483002338883071483 : Int) * 9171915670268779639636754432 + (5883264213249409948719140625 : Int) * 5870026028972018969367522836480000) * (5870026028972018969367522836480000 : Int) = (-1272676212180691115822088883071483 : Int) * 5870026028972018969367522836480000 * 9171915670268779639636754432 := rfl
  have hBridge77 : ((q11EdgeS004G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P06AtanValue.hi)) = N3.frac (-1272676212180691115822088883071483) (5870026028972018969367522836480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1467506507243004742341880709120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-238384342215 : Int) * 1467506507243004742341880709120000 ≤ (-318169053048323536398490560432303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245112369897650799276981718351872 rfl
  have hInt80 : (-318169053048323536398490560432303 : Int) * 1099511627776 < ((-238384342215 : Int)+1) * 1467506507243004742341880709120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1222394137345353943064898990768127 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P06AtanValue.lo))) = N3.frac (-238384342215) 1099511627776 := root129_rdn_cert (-238384342215 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5870026028972018969367522836480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-238384342212 : Int)-1) * 5870026028972018969367522836480000 < (-1272676212180691115822088883071483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3097575201028431777060756433928191 rfl
  have hInt84 : (-1272676212180691115822088883071483 : Int) * 1099511627776 ≤ (-238384342212 : Int) * 5870026028972018969367522836480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2772450827943587192306766402551808 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P06AtanValue.hi))) = N3.frac (-238384342212) 1099511627776 := root129_rup_cert (-238384342212 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082P06.g.lo = N3.frac (-238384342215) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-238384342215 : Int) * 1099511627776 = (-238384342215 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P06AtanValue.lo))) = q11EdgeS004G001082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082P06.g.hi = N3.frac (-59596085553) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-238384342212 : Int) * 274877906944 = (-59596085553 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P06AtanValue.hi))) = q11EdgeS004G001082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082P06.l.lo = N3.frac (85262901137) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (85262901137 : Int) * 274877906944 = (85262901137 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P06LogValue.lo) = q11EdgeS004G001082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082P06.l.hi = N3.frac (341051604549) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (341051604549 : Int) * 1099511627776 = (341051604549 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P06LogValue.hi) = q11EdgeS004G001082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082P06.a.lo = N3.frac (1263378075793) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1263378075793 : Int) * 1099511627776 = (1263378075793 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G001082P06AtanValue.lo = q11EdgeS004G001082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082P06.a.hi = N3.frac (1263378075795) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1263378075795 : Int) * 1099511627776 = (1263378075795 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G001082P06AtanValue.hi = q11EdgeS004G001082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082P06_exact : edge (q11EdgeS004G001082X - pinnedEdge 6) q11EdgeS004G001082Y = q11EdgeS004G001082P06 := by
  rw [q11EdgeS004G001082P06U_exact]
  exact q11EdgeS004G001082P06AtU_exact

end Li2Lean.P0.Q11Data
end
