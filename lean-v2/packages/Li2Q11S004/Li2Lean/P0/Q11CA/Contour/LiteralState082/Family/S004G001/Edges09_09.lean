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
def q11EdgeS004G001082F00U : Rat := ((14650497398902207565229 : Rat) / 5338757572619232605000)
def q11EdgeS004G001082F00LogArgument : Rat := ((223519466968102938097903238039040440289822441 : Rat) / 28502332419199200701929519139095086025000000)
def q11EdgeS004G001082F00AtanArgument : Rat := ((4883499132967402521743 : Rat) / 993444788650000000000)
theorem q11EdgeS004G001082F00U_exact : q11EdgeS004G001082X + frequencyEdge 0 = q11EdgeS004G001082F00U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11981118612592591262729 : Int) * 2 + (1 : Int) * 5338757572619232605000) * (5338757572619232605000 : Int) = (14650497398902207565229 : Int) * 5338757572619232605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G001082X + frequencyEdge 0) = N3.frac (14650497398902207565229) (5338757572619232605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082F00U = N3.frac (14650497398902207565229) (5338757572619232605000) := rfl
  have hInt9 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14650497398902207565229 : Int) * 5338757572619232605000 = (14650497398902207565229 : Int) * 5338757572619232605000 := rfl
  have hBridge12 : (q11EdgeS004G001082X + frequencyEdge 0) = q11EdgeS004G001082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G001082F00LogArgument_exact : q11EdgeS004G001082F00U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082F00LogArgument := by
  have hBridge1 : q11EdgeS004G001082F00U = N3.frac (14650497398902207565229) (5338757572619232605000) := rfl
  have hInt2 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14650497398902207565229 : Int) * (14650497398902207565229 : Int) * (28502332419199200701929519139095086025000000 : Int) = (214637074035240349578500738039040440289822441 : Int) * 5338757572619232605000 * 5338757572619232605000 := rfl
  have hBridge6 : (q11EdgeS004G001082F00U * q11EdgeS004G001082F00U) = N3.frac (214637074035240349578500738039040440289822441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F00U ^ 2) = (q11EdgeS004G001082F00U * q11EdgeS004G001082F00U) := pow_two q11EdgeS004G001082F00U
  have hBridge8 : (q11EdgeS004G001082F00U ^ 2) = N3.frac (214637074035240349578500738039040440289822441) (28502332419199200701929519139095086025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((214637074035240349578500738039040440289822441 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 28502332419199200701929519139095086025000000) * (28502332419199200701929519139095086025000000 : Int) = (223519466968102938097903238039040440289822441 : Int) * 28502332419199200701929519139095086025000000 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082F00U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (223519466968102938097903238039040440289822441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082F00LogArgument = N3.frac (223519466968102938097903238039040440289822441) (28502332419199200701929519139095086025000000) := rfl
  have hInt23 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (223519466968102938097903238039040440289822441 : Int) * 28502332419199200701929519139095086025000000 = (223519466968102938097903238039040440289822441 : Int) * 28502332419199200701929519139095086025000000 := rfl
  have hBridge26 : ((q11EdgeS004G001082F00U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082F00AtanArgument_exact : q11EdgeS004G001082F00U / q11EdgeS004G001082Y = q11EdgeS004G001082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G001082F00U = N3.frac (14650497398902207565229) (5338757572619232605000) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14650497398902207565229 : Int) * 1067751514523846521 * (993444788650000000000 : Int) = (4883499132967402521743 : Int) * 5338757572619232605000 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082F00U / q11EdgeS004G001082Y) = N3.frac (4883499132967402521743) (993444788650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082F00AtanArgument = N3.frac (4883499132967402521743) (993444788650000000000) := rfl
  have hInt10 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4883499132967402521743 : Int) * 993444788650000000000 = (4883499132967402521743 : Int) * 993444788650000000000 := rfl
  have hBridge13 : (q11EdgeS004G001082F00U / q11EdgeS004G001082Y) = q11EdgeS004G001082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082F00LogK : Int := 3
def q11EdgeS004G001082F00LogDown : Rat := ((538908205281 : Rat) / 549755813888)
def q11EdgeS004G001082F00LogUp : Rat := ((1077816410563 : Rat) / 1099511627776)
def q11EdgeS004G001082F00LogY : Rat := ((-10847608607 : Rat) / 1088664019169)
theorem q11EdgeS004G001082F00LogK_exact : logRed q11EdgeS004G001082F00LogArgument = q11EdgeS004G001082F00LogK := by
  have hBridge1 : q11EdgeS004G001082F00LogArgument = N3.frac (223519466968102938097903238039040440289822441) (28502332419199200701929519139095086025000000) := rfl
  have hInt2 : (28502332419199200701929519139095086025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2644725182595550828597994957111625053492839 : Int) * 223519466968102938097903238039040440289822441 + (20740322384728016954473279599516682945955527 : Int) * 28502332419199200701929519139095086025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082F00LogArgument.num = (223519466968102938097903238039040440289822441 : Int) ∧ q11EdgeS004G001082F00LogArgument.den = (28502332419199200701929519139095086025000000 : Nat) := N3.canonical hInt2 (-2644725182595550828597994957111625053492839) (20740322384728016954473279599516682945955527) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 223519466968102938097903238039040440289822441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (223519466968102938097903238039040440289822441 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 223519466968102938097903238039040440289822441 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28502332419199200701929519139095086025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28502332419199200701929519139095086025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28502332419199200701929519139095086025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (228018659353593605615436153112760688200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223519466968102938097903238039040440289822441 : Int) * 1 * (228018659353593605615436153112760688200000000 : Int) = (223519466968102938097903238039040440289822441 : Int) * 28502332419199200701929519139095086025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G001082F00LogArgument / pow2z (3 : Int)) = N3.frac (223519466968102938097903238039040440289822441) (228018659353593605615436153112760688200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (228018659353593605615436153112760688200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228018659353593605615436153112760688199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (223519466968102938097903238039040440289822441 : Int) * 3 ≤ (4 : Int) * 228018659353593605615436153112760688200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241516236510065608168034898333921431930532677 rfl
  have hBridge42 : (q11EdgeS004G001082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (228018659353593605615436153112760688200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228018659353593605615436153112760688199999999 rfl
  have hInt45 : (2 : Int) * 228018659353593605615436153112760688200000000 ≤ (223519466968102938097903238039040440289822441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214521082197121603062837407891599944469467323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G001082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G001082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 223519466968102938097903238039040440289822441 : Int) - (Nat.log2 28502332419199200701929519139095086025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G001082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G001082F00LogDown_exact : rdn (q11EdgeS004G001082F00LogArgument / pow2z q11EdgeS004G001082F00LogK) = q11EdgeS004G001082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G001082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G001082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F00LogArgument = N3.frac (223519466968102938097903238039040440289822441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228018659353593605615436153112760688200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (223519466968102938097903238039040440289822441 : Int) * 1 * (228018659353593605615436153112760688200000000 : Int) = (223519466968102938097903238039040440289822441 : Int) * 28502332419199200701929519139095086025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F00LogArgument / pow2z q11EdgeS004G001082F00LogK) = N3.frac (223519466968102938097903238039040440289822441) (228018659353593605615436153112760688200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (228018659353593605615436153112760688200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1077816410562 : Int) * 228018659353593605615436153112760688200000000 ≤ (223519466968102938097903238039040440289822441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73057778648913020765388545929536541523721216 rfl
  have hInt18 : (223519466968102938097903238039040440289822441 : Int) * 1099511627776 < ((1077816410562 : Int)+1) * 228018659353593605615436153112760688200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154960880704680584850047607183224146676278783 rfl
  have hBridge19 : (rdn (q11EdgeS004G001082F00LogArgument / pow2z q11EdgeS004G001082F00LogK)) = N3.frac (1077816410562) 1099511627776 := root129_rdn_cert (1077816410562 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082F00LogDown = N3.frac (538908205281) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1077816410562 : Int) * 549755813888 = (538908205281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G001082F00LogArgument / pow2z q11EdgeS004G001082F00LogK)) = q11EdgeS004G001082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082F00LogUp_exact : rup (q11EdgeS004G001082F00LogArgument / pow2z q11EdgeS004G001082F00LogK) = q11EdgeS004G001082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G001082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G001082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F00LogArgument = N3.frac (223519466968102938097903238039040440289822441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228018659353593605615436153112760688200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (223519466968102938097903238039040440289822441 : Int) * 1 * (228018659353593605615436153112760688200000000 : Int) = (223519466968102938097903238039040440289822441 : Int) * 28502332419199200701929519139095086025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F00LogArgument / pow2z q11EdgeS004G001082F00LogK) = N3.frac (223519466968102938097903238039040440289822441) (228018659353593605615436153112760688200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (228018659353593605615436153112760688200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1077816410563 : Int)-1) * 228018659353593605615436153112760688200000000 < (223519466968102938097903238039040440289822441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73057778648913020765388545929536541523721215 rfl
  have hInt18 : (223519466968102938097903238039040440289822441 : Int) * 1099511627776 ≤ (1077816410563 : Int) * 228018659353593605615436153112760688200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154960880704680584850047607183224146676278784 rfl
  have hBridge19 : (rup (q11EdgeS004G001082F00LogArgument / pow2z q11EdgeS004G001082F00LogK)) = N3.frac (1077816410563) 1099511627776 := root129_rup_cert (1077816410563 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082F00LogUp = N3.frac (1077816410563) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1077816410563 : Int) * 1099511627776 = (1077816410563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G001082F00LogArgument / pow2z q11EdgeS004G001082F00LogK)) = q11EdgeS004G001082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082F00LogY_exact : logCoordinate q11EdgeS004G001082F00LogDown = q11EdgeS004G001082F00LogY := by
  have hBridge1 : q11EdgeS004G001082F00LogDown = N3.frac (538908205281) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((538908205281 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-10847608607 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082F00LogDown - (1 : Rat)) = N3.frac (-10847608607) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((538908205281 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1088664019169 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082F00LogDown + (1 : Rat)) = N3.frac (1088664019169) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-10847608607 : Int) * 549755813888 * (1088664019169 : Int) = (-10847608607 : Int) * 549755813888 * (1088664019169 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082F00LogDown - (1 : Rat)) / (q11EdgeS004G001082F00LogDown + (1 : Rat))) = N3.frac (-10847608607) (1088664019169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082F00LogDown = ((q11EdgeS004G001082F00LogDown - (1 : Rat)) / (q11EdgeS004G001082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082F00LogDown = N3.frac (-10847608607) (1088664019169) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082F00LogY = N3.frac (-10847608607) (1088664019169) := rfl
  have hInt23 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-10847608607 : Int) * 1088664019169 = (-10847608607 : Int) * 1088664019169 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082F00LogDown = q11EdgeS004G001082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082F00LogH0 : Rat := ((736654120754084799116412945184994587982216839062330315190664747741308200981535833228322712476381335962437830696469218760388 : Rat) / 736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315)
def q11EdgeS004G001082F00LogH1 : Rat := ((207188729622124200301801099631189561442777392013843492738867316811272926594748829357935053378781577 : Rat) / 621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915)
def q11EdgeS004G001082F00LogH2 : Rat := ((104890116293756777957213795881124306244417144266413788306798572254050679328 : Rat) / 524413388611095492495416553525925120384109364460928083120096063417876171515)
def q11EdgeS004G001082F00LogH3 : Rat := ((12643040399351805439874499017240090915751109571245 : Rat) / 88494448604488504148082856319075619010767442527423)
def q11EdgeS004G001082F00LogH4 : Rat := ((1185285622588874976207292 : Rat) / 10666704119698807195055049)
def q11EdgeS004G001082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082F00LogP1 : Rat := ((117670612490660480449 : Rat) / 1185189346633200799450561)
def q11EdgeS004G001082F00LogP2 : Rat := ((13846373043927182278043436650443511241601 : Rat) / 1404673787372833399175918354271041571599483214721)
def q11EdgeS004G001082F00LogP3 : Rat := ((1629311196853082472302319191556508969825778024550479175958849 : Rat) / 1664804408289192039667989058812460699632093220510882803555860518786908481)
def q11EdgeS004G001082F00LogP4 : Rat := ((191722046471593303251155611016276312768958788792900198879497678374726460593043201 : Rat) / 1973108448932339974620044571334492854595819929119068514385926535661811564439600458114224591107841)
def q11EdgeS004G001082F00LogP5 : Rat := ((22560050636275256043082545859262141500335088062194820499677734409255210277700639017644854469672877249 : Rat) / 2338507113426568260036201308719233908869488190021299604932112634933796430880005445678614714036383356625322362359098948801)
def q11EdgeS004G001082F00LogP6 : Rat := ((2654654976190824063194806815686814653046665902543394594516459830521710472478704813110467075489282588233085438858541404801 : Rat) / 2771573717859126828879190119020843393490087782907967662696245153441107777707700671685249874136534278395447358339958485301555522353731273469727361)
theorem q11EdgeS004G001082F00LogH6_exact : hsum (q11EdgeS004G001082F00LogY ^ 2) 6 0 = q11EdgeS004G001082F00LogH6 := by
  have hBridge1 : q11EdgeS004G001082F00LogY = N3.frac (-10847608607) (1088664019169) := rfl
  have hInt2 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10847608607 : Int) * (-10847608607 : Int) * (1185189346633200799450561 : Int) = (117670612490660480449 : Int) * 1088664019169 * 1088664019169 := rfl
  have hBridge6 : (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) = N3.frac (117670612490660480449) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F00LogY ^ 2) = (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) := pow_two q11EdgeS004G001082F00LogY
  have hBridge8 : (q11EdgeS004G001082F00LogY ^ 2) = N3.frac (117670612490660480449) (1185189346633200799450561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082F00LogH5_exact : hsum (q11EdgeS004G001082F00LogY ^ 2) 5 1 = q11EdgeS004G001082F00LogH5 := by
  have hBridge1 : q11EdgeS004G001082F00LogY = N3.frac (-10847608607) (1088664019169) := rfl
  have hInt2 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10847608607 : Int) * (-10847608607 : Int) * (1185189346633200799450561 : Int) = (117670612490660480449 : Int) * 1088664019169 * 1088664019169 := rfl
  have hBridge6 : (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) = N3.frac (117670612490660480449) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F00LogY ^ 2) = (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) := pow_two q11EdgeS004G001082F00LogY
  have hBridge8 : (q11EdgeS004G001082F00LogY ^ 2) = N3.frac (117670612490660480449) (1185189346633200799450561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117670612490660480449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1185189346633200799450561 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH6)) = q11EdgeS004G001082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F00LogY ^ 2) 5 0 q11EdgeS004G001082F00LogH6 q11EdgeS004G001082F00LogH5 q11EdgeS004G001082F00LogH6_exact hBridge32
theorem q11EdgeS004G001082F00LogH4_exact : hsum (q11EdgeS004G001082F00LogY ^ 2) 4 2 = q11EdgeS004G001082F00LogH4 := by
  have hBridge1 : q11EdgeS004G001082F00LogY = N3.frac (-10847608607) (1088664019169) := rfl
  have hInt2 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10847608607 : Int) * (-10847608607 : Int) * (1185189346633200799450561 : Int) = (117670612490660480449 : Int) * 1088664019169 * 1088664019169 := rfl
  have hBridge6 : (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) = N3.frac (117670612490660480449) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F00LogY ^ 2) = (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) := pow_two q11EdgeS004G001082F00LogY
  have hBridge8 : (q11EdgeS004G001082F00LogY ^ 2) = N3.frac (117670612490660480449) (1185189346633200799450561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F00LogH4 = N3.frac (1185285622588874976207292) (10666704119698807195055049) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117670612490660480449 : Int) * (1 : Int) * (1185189346633200799450561 : Int) = (10697328408241861859 : Int) * 1185189346633200799450561 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH5) = N3.frac (10697328408241861859) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10666704119698807195055049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1185189346633200799450561 + (10697328408241861859 : Int) * 9) * (10666704119698807195055049 : Int) = (1185285622588874976207292 : Int) * 9 * 1185189346633200799450561 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH5)) = N3.frac (1185285622588874976207292) (10666704119698807195055049) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10666704119698807195055049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10666704119698807195055049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1185285622588874976207292 : Int) * 10666704119698807195055049 = (1185285622588874976207292 : Int) * 10666704119698807195055049 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH5)) = q11EdgeS004G001082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F00LogY ^ 2) 4 1 q11EdgeS004G001082F00LogH5 q11EdgeS004G001082F00LogH4 q11EdgeS004G001082F00LogH5_exact hBridge32
theorem q11EdgeS004G001082F00LogH3_exact : hsum (q11EdgeS004G001082F00LogY ^ 2) 3 3 = q11EdgeS004G001082F00LogH3 := by
  have hBridge1 : q11EdgeS004G001082F00LogY = N3.frac (-10847608607) (1088664019169) := rfl
  have hInt2 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10847608607 : Int) * (-10847608607 : Int) * (1185189346633200799450561 : Int) = (117670612490660480449 : Int) * 1088664019169 * 1088664019169 := rfl
  have hBridge6 : (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) = N3.frac (117670612490660480449) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F00LogY ^ 2) = (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) := pow_two q11EdgeS004G001082F00LogY
  have hBridge8 : (q11EdgeS004G001082F00LogY ^ 2) = N3.frac (117670612490660480449) (1185189346633200799450561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F00LogH3 = N3.frac (12643040399351805439874499017240090915751109571245) (88494448604488504148082856319075619010767442527423) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F00LogH4 = N3.frac (1185285622588874976207292) (10666704119698807195055049) := rfl
  have hInt19 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10666704119698807195055049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12642064086355500592583265188439374144395348932489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117670612490660480449 : Int) * (1185285622588874976207292 : Int) * (12642064086355500592583265188439374144395348932489 : Int) = (139473285186406755890546971530967336537234108 : Int) * 1185189346633200799450561 * 10666704119698807195055049 := rfl
  have hBridge23 : ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH4) = N3.frac (139473285186406755890546971530967336537234108) (12642064086355500592583265188439374144395348932489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12642064086355500592583265188439374144395348932489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88494448604488504148082856319075619010767442527423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12642064086355500592583265188439374144395348932489 + (139473285186406755890546971530967336537234108 : Int) * 7) * (88494448604488504148082856319075619010767442527423 : Int) = (12643040399351805439874499017240090915751109571245 : Int) * 7 * 12642064086355500592583265188439374144395348932489 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH4)) = N3.frac (12643040399351805439874499017240090915751109571245) (88494448604488504148082856319075619010767442527423) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88494448604488504148082856319075619010767442527423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88494448604488504148082856319075619010767442527423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12643040399351805439874499017240090915751109571245 : Int) * 88494448604488504148082856319075619010767442527423 = (12643040399351805439874499017240090915751109571245 : Int) * 88494448604488504148082856319075619010767442527423 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH4)) = q11EdgeS004G001082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F00LogY ^ 2) 3 2 q11EdgeS004G001082F00LogH4 q11EdgeS004G001082F00LogH3 q11EdgeS004G001082F00LogH4_exact hBridge32
theorem q11EdgeS004G001082F00LogH2_exact : hsum (q11EdgeS004G001082F00LogY ^ 2) 2 4 = q11EdgeS004G001082F00LogH2 := by
  have hBridge1 : q11EdgeS004G001082F00LogY = N3.frac (-10847608607) (1088664019169) := rfl
  have hInt2 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10847608607 : Int) * (-10847608607 : Int) * (1185189346633200799450561 : Int) = (117670612490660480449 : Int) * 1088664019169 * 1088664019169 := rfl
  have hBridge6 : (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) = N3.frac (117670612490660480449) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F00LogY ^ 2) = (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) := pow_two q11EdgeS004G001082F00LogY
  have hBridge8 : (q11EdgeS004G001082F00LogY ^ 2) = N3.frac (117670612490660480449) (1185189346633200799450561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F00LogH2 = N3.frac (104890116293756777957213795881124306244417144266413788306798572254050679328) (524413388611095492495416553525925120384109364460928083120096063417876171515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F00LogH3 = N3.frac (12643040399351805439874499017240090915751109571245) (88494448604488504148082856319075619010767442527423) := rfl
  have hInt19 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88494448604488504148082856319075619010767442527423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104882677722219098499083310705185024076821872892185616624019212683575234303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117670612490660480449 : Int) * (12643040399351805439874499017240090915751109571245 : Int) * (104882677722219098499083310705185024076821872892185616624019212683575234303 : Int) = (1487714307535891626097035187856433519054274845634336555871914095089005 : Int) * 1185189346633200799450561 * 88494448604488504148082856319075619010767442527423 := rfl
  have hBridge23 : ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH3) = N3.frac (1487714307535891626097035187856433519054274845634336555871914095089005) (104882677722219098499083310705185024076821872892185616624019212683575234303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104882677722219098499083310705185024076821872892185616624019212683575234303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (524413388611095492495416553525925120384109364460928083120096063417876171515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 104882677722219098499083310705185024076821872892185616624019212683575234303 + (1487714307535891626097035187856433519054274845634336555871914095089005 : Int) * 5) * (524413388611095492495416553525925120384109364460928083120096063417876171515 : Int) = (104890116293756777957213795881124306244417144266413788306798572254050679328 : Int) * 5 * 104882677722219098499083310705185024076821872892185616624019212683575234303 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH3)) = N3.frac (104890116293756777957213795881124306244417144266413788306798572254050679328) (524413388611095492495416553525925120384109364460928083120096063417876171515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (524413388611095492495416553525925120384109364460928083120096063417876171515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (524413388611095492495416553525925120384109364460928083120096063417876171515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104890116293756777957213795881124306244417144266413788306798572254050679328 : Int) * 524413388611095492495416553525925120384109364460928083120096063417876171515 = (104890116293756777957213795881124306244417144266413788306798572254050679328 : Int) * 524413388611095492495416553525925120384109364460928083120096063417876171515 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH3)) = q11EdgeS004G001082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F00LogY ^ 2) 2 3 q11EdgeS004G001082F00LogH3 q11EdgeS004G001082F00LogH2 q11EdgeS004G001082F00LogH3_exact hBridge32
theorem q11EdgeS004G001082F00LogH1_exact : hsum (q11EdgeS004G001082F00LogY ^ 2) 1 5 = q11EdgeS004G001082F00LogH1 := by
  have hBridge1 : q11EdgeS004G001082F00LogY = N3.frac (-10847608607) (1088664019169) := rfl
  have hInt2 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10847608607 : Int) * (-10847608607 : Int) * (1185189346633200799450561 : Int) = (117670612490660480449 : Int) * 1088664019169 * 1088664019169 := rfl
  have hBridge6 : (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) = N3.frac (117670612490660480449) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F00LogY ^ 2) = (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) := pow_two q11EdgeS004G001082F00LogY
  have hBridge8 : (q11EdgeS004G001082F00LogY ^ 2) = N3.frac (117670612490660480449) (1185189346633200799450561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F00LogH1 = N3.frac (207188729622124200301801099631189561442777392013843492738867316811272926594748829357935053378781577) (621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F00LogH2 = N3.frac (104890116293756777957213795881124306244417144266413788306798572254050679328) (524413388611095492495416553525925120384109364460928083120096063417876171515) := rfl
  have hInt19 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (524413388611095492495416553525925120384109364460928083120096063417876171515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117670612490660480449 : Int) * (104890116293756777957213795881124306244417144266413788306798572254050679328 : Int) * (621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915 : Int) = (12342484228502966696419641067811710216299456341298728345030566782712328590781255941471312458272 : Int) * 1185189346633200799450561 * 524413388611095492495416553525925120384109364460928083120096063417876171515 := rfl
  have hBridge23 : ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH2) = N3.frac (12342484228502966696419641067811710216299456341298728345030566782712328590781255941471312458272) (621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915 + (12342484228502966696419641067811710216299456341298728345030566782712328590781255941471312458272 : Int) * 3) * (621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915 : Int) = (207188729622124200301801099631189561442777392013843492738867316811272926594748829357935053378781577 : Int) * 3 * 621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH2)) = N3.frac (207188729622124200301801099631189561442777392013843492738867316811272926594748829357935053378781577) (621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (207188729622124200301801099631189561442777392013843492738867316811272926594748829357935053378781577 : Int) * 621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915 = (207188729622124200301801099631189561442777392013843492738867316811272926594748829357935053378781577 : Int) * 621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH2)) = q11EdgeS004G001082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F00LogY ^ 2) 1 4 q11EdgeS004G001082F00LogH2 q11EdgeS004G001082F00LogH1 q11EdgeS004G001082F00LogH2_exact hBridge32
theorem q11EdgeS004G001082F00LogH0_exact : hsum (q11EdgeS004G001082F00LogY ^ 2) 0 6 = q11EdgeS004G001082F00LogH0 := by
  have hBridge1 : q11EdgeS004G001082F00LogY = N3.frac (-10847608607) (1088664019169) := rfl
  have hInt2 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10847608607 : Int) * (-10847608607 : Int) * (1185189346633200799450561 : Int) = (117670612490660480449 : Int) * 1088664019169 * 1088664019169 := rfl
  have hBridge6 : (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) = N3.frac (117670612490660480449) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F00LogY ^ 2) = (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) := pow_two q11EdgeS004G001082F00LogY
  have hBridge8 : (q11EdgeS004G001082F00LogY ^ 2) = N3.frac (117670612490660480449) (1185189346633200799450561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F00LogH0 = N3.frac (736654120754084799116412945184994587982216839062330315190664747741308200981535833228322712476381335962437830696469218760388) (736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F00LogH1 = N3.frac (207188729622124200301801099631189561442777392013843492738867316811272926594748829357935053378781577) (621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915) := rfl
  have hInt19 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117670612490660480449 : Int) * (207188729622124200301801099631189561442777392013843492738867316811272926594748829357935053378781577 : Int) * (736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315 : Int) = (24380024715797205009532938435906688328059205620939637049267737162325254334117839559077554920578625461286553353049888073 : Int) * 1185189346633200799450561 * 621529161413687092005314039970365249197683277672506582031566858733470642798474144305980746198969915 := rfl
  have hBridge23 : ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH1) = N3.frac (24380024715797205009532938435906688328059205620939637049267737162325254334117839559077554920578625461286553353049888073) (736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315 + (24380024715797205009532938435906688328059205620939637049267737162325254334117839559077554920578625461286553353049888073 : Int) * 1) * (736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315 : Int) = (736654120754084799116412945184994587982216839062330315190664747741308200981535833228322712476381335962437830696469218760388 : Int) * 1 * 736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH1)) = N3.frac (736654120754084799116412945184994587982216839062330315190664747741308200981535833228322712476381335962437830696469218760388) (736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (736654120754084799116412945184994587982216839062330315190664747741308200981535833228322712476381335962437830696469218760388 : Int) * 736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315 = (736654120754084799116412945184994587982216839062330315190664747741308200981535833228322712476381335962437830696469218760388 : Int) * 736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082F00LogY ^ 2) * q11EdgeS004G001082F00LogH1)) = q11EdgeS004G001082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F00LogY ^ 2) 0 5 q11EdgeS004G001082F00LogH1 q11EdgeS004G001082F00LogH0 q11EdgeS004G001082F00LogH1_exact hBridge32
theorem q11EdgeS004G001082F00LogP0_exact : (q11EdgeS004G001082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082F00LogP0 := by
  have hBridge1 : q11EdgeS004G001082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082F00LogP1_exact : (q11EdgeS004G001082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082F00LogP1 := by
  have hBridge1 : q11EdgeS004G001082F00LogP1 = N3.frac (117670612490660480449) (1185189346633200799450561) := rfl
  have hBridge2 : q11EdgeS004G001082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082F00LogY = N3.frac (-10847608607) (1088664019169) := rfl
  have hInt4 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10847608607 : Int) * (-10847608607 : Int) * (1185189346633200799450561 : Int) = (117670612490660480449 : Int) * 1088664019169 * 1088664019169 := rfl
  have hBridge8 : (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) = N3.frac (117670612490660480449) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F00LogY ^ 2) = (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) := pow_two q11EdgeS004G001082F00LogY
  have hBridge10 : (q11EdgeS004G001082F00LogY ^ 2) = N3.frac (117670612490660480449) (1185189346633200799450561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (117670612490660480449 : Int) * (1185189346633200799450561 : Int) = (117670612490660480449 : Int) * 1 * 1185189346633200799450561 := rfl
  have hBridge15 : (q11EdgeS004G001082F00LogP0 * (q11EdgeS004G001082F00LogY ^ 2)) = N3.frac (117670612490660480449) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117670612490660480449 : Int) * 1185189346633200799450561 = (117670612490660480449 : Int) * 1185189346633200799450561 := rfl
  have hBridge19 : (q11EdgeS004G001082F00LogP0 * (q11EdgeS004G001082F00LogY ^ 2)) = q11EdgeS004G001082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F00LogY ^ 2) 0 q11EdgeS004G001082F00LogP0 q11EdgeS004G001082F00LogP1 q11EdgeS004G001082F00LogP0_exact hBridge19
theorem q11EdgeS004G001082F00LogP2_exact : (q11EdgeS004G001082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082F00LogP2 := by
  have hBridge1 : q11EdgeS004G001082F00LogP2 = N3.frac (13846373043927182278043436650443511241601) (1404673787372833399175918354271041571599483214721) := rfl
  have hBridge2 : q11EdgeS004G001082F00LogP1 = N3.frac (117670612490660480449) (1185189346633200799450561) := rfl
  have hBridge3 : q11EdgeS004G001082F00LogY = N3.frac (-10847608607) (1088664019169) := rfl
  have hInt4 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10847608607 : Int) * (-10847608607 : Int) * (1185189346633200799450561 : Int) = (117670612490660480449 : Int) * 1088664019169 * 1088664019169 := rfl
  have hBridge8 : (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) = N3.frac (117670612490660480449) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F00LogY ^ 2) = (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) := pow_two q11EdgeS004G001082F00LogY
  have hBridge10 : (q11EdgeS004G001082F00LogY ^ 2) = N3.frac (117670612490660480449) (1185189346633200799450561) := hBridge9.trans hBridge8
  have hInt11 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1404673787372833399175918354271041571599483214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117670612490660480449 : Int) * (117670612490660480449 : Int) * (1404673787372833399175918354271041571599483214721 : Int) = (13846373043927182278043436650443511241601 : Int) * 1185189346633200799450561 * 1185189346633200799450561 := rfl
  have hBridge15 : (q11EdgeS004G001082F00LogP1 * (q11EdgeS004G001082F00LogY ^ 2)) = N3.frac (13846373043927182278043436650443511241601) (1404673787372833399175918354271041571599483214721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1404673787372833399175918354271041571599483214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1404673787372833399175918354271041571599483214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13846373043927182278043436650443511241601 : Int) * 1404673787372833399175918354271041571599483214721 = (13846373043927182278043436650443511241601 : Int) * 1404673787372833399175918354271041571599483214721 := rfl
  have hBridge19 : (q11EdgeS004G001082F00LogP1 * (q11EdgeS004G001082F00LogY ^ 2)) = q11EdgeS004G001082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F00LogY ^ 2) 1 q11EdgeS004G001082F00LogP1 q11EdgeS004G001082F00LogP2 q11EdgeS004G001082F00LogP1_exact hBridge19
theorem q11EdgeS004G001082F00LogP3_exact : (q11EdgeS004G001082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082F00LogP3 := by
  have hBridge1 : q11EdgeS004G001082F00LogP3 = N3.frac (1629311196853082472302319191556508969825778024550479175958849) (1664804408289192039667989058812460699632093220510882803555860518786908481) := rfl
  have hBridge2 : q11EdgeS004G001082F00LogP2 = N3.frac (13846373043927182278043436650443511241601) (1404673787372833399175918354271041571599483214721) := rfl
  have hBridge3 : q11EdgeS004G001082F00LogY = N3.frac (-10847608607) (1088664019169) := rfl
  have hInt4 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10847608607 : Int) * (-10847608607 : Int) * (1185189346633200799450561 : Int) = (117670612490660480449 : Int) * 1088664019169 * 1088664019169 := rfl
  have hBridge8 : (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) = N3.frac (117670612490660480449) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F00LogY ^ 2) = (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) := pow_two q11EdgeS004G001082F00LogY
  have hBridge10 : (q11EdgeS004G001082F00LogY ^ 2) = N3.frac (117670612490660480449) (1185189346633200799450561) := hBridge9.trans hBridge8
  have hInt11 : (1404673787372833399175918354271041571599483214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1664804408289192039667989058812460699632093220510882803555860518786908481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13846373043927182278043436650443511241601 : Int) * (117670612490660480449 : Int) * (1664804408289192039667989058812460699632093220510882803555860518786908481 : Int) = (1629311196853082472302319191556508969825778024550479175958849 : Int) * 1404673787372833399175918354271041571599483214721 * 1185189346633200799450561 := rfl
  have hBridge15 : (q11EdgeS004G001082F00LogP2 * (q11EdgeS004G001082F00LogY ^ 2)) = N3.frac (1629311196853082472302319191556508969825778024550479175958849) (1664804408289192039667989058812460699632093220510882803555860518786908481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1664804408289192039667989058812460699632093220510882803555860518786908481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1664804408289192039667989058812460699632093220510882803555860518786908481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1629311196853082472302319191556508969825778024550479175958849 : Int) * 1664804408289192039667989058812460699632093220510882803555860518786908481 = (1629311196853082472302319191556508969825778024550479175958849 : Int) * 1664804408289192039667989058812460699632093220510882803555860518786908481 := rfl
  have hBridge19 : (q11EdgeS004G001082F00LogP2 * (q11EdgeS004G001082F00LogY ^ 2)) = q11EdgeS004G001082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F00LogY ^ 2) 2 q11EdgeS004G001082F00LogP2 q11EdgeS004G001082F00LogP3 q11EdgeS004G001082F00LogP2_exact hBridge19
theorem q11EdgeS004G001082F00LogP4_exact : (q11EdgeS004G001082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082F00LogP4 := by
  have hBridge1 : q11EdgeS004G001082F00LogP4 = N3.frac (191722046471593303251155611016276312768958788792900198879497678374726460593043201) (1973108448932339974620044571334492854595819929119068514385926535661811564439600458114224591107841) := rfl
  have hBridge2 : q11EdgeS004G001082F00LogP3 = N3.frac (1629311196853082472302319191556508969825778024550479175958849) (1664804408289192039667989058812460699632093220510882803555860518786908481) := rfl
  have hBridge3 : q11EdgeS004G001082F00LogY = N3.frac (-10847608607) (1088664019169) := rfl
  have hInt4 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10847608607 : Int) * (-10847608607 : Int) * (1185189346633200799450561 : Int) = (117670612490660480449 : Int) * 1088664019169 * 1088664019169 := rfl
  have hBridge8 : (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) = N3.frac (117670612490660480449) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F00LogY ^ 2) = (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) := pow_two q11EdgeS004G001082F00LogY
  have hBridge10 : (q11EdgeS004G001082F00LogY ^ 2) = N3.frac (117670612490660480449) (1185189346633200799450561) := hBridge9.trans hBridge8
  have hInt11 : (1664804408289192039667989058812460699632093220510882803555860518786908481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1973108448932339974620044571334492854595819929119068514385926535661811564439600458114224591107841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1629311196853082472302319191556508969825778024550479175958849 : Int) * (117670612490660480449 : Int) * (1973108448932339974620044571334492854595819929119068514385926535661811564439600458114224591107841 : Int) = (191722046471593303251155611016276312768958788792900198879497678374726460593043201 : Int) * 1664804408289192039667989058812460699632093220510882803555860518786908481 * 1185189346633200799450561 := rfl
  have hBridge15 : (q11EdgeS004G001082F00LogP3 * (q11EdgeS004G001082F00LogY ^ 2)) = N3.frac (191722046471593303251155611016276312768958788792900198879497678374726460593043201) (1973108448932339974620044571334492854595819929119068514385926535661811564439600458114224591107841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1973108448932339974620044571334492854595819929119068514385926535661811564439600458114224591107841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1973108448932339974620044571334492854595819929119068514385926535661811564439600458114224591107841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (191722046471593303251155611016276312768958788792900198879497678374726460593043201 : Int) * 1973108448932339974620044571334492854595819929119068514385926535661811564439600458114224591107841 = (191722046471593303251155611016276312768958788792900198879497678374726460593043201 : Int) * 1973108448932339974620044571334492854595819929119068514385926535661811564439600458114224591107841 := rfl
  have hBridge19 : (q11EdgeS004G001082F00LogP3 * (q11EdgeS004G001082F00LogY ^ 2)) = q11EdgeS004G001082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F00LogY ^ 2) 3 q11EdgeS004G001082F00LogP3 q11EdgeS004G001082F00LogP4 q11EdgeS004G001082F00LogP3_exact hBridge19
theorem q11EdgeS004G001082F00LogP5_exact : (q11EdgeS004G001082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082F00LogP5 := by
  have hBridge1 : q11EdgeS004G001082F00LogP5 = N3.frac (22560050636275256043082545859262141500335088062194820499677734409255210277700639017644854469672877249) (2338507113426568260036201308719233908869488190021299604932112634933796430880005445678614714036383356625322362359098948801) := rfl
  have hBridge2 : q11EdgeS004G001082F00LogP4 = N3.frac (191722046471593303251155611016276312768958788792900198879497678374726460593043201) (1973108448932339974620044571334492854595819929119068514385926535661811564439600458114224591107841) := rfl
  have hBridge3 : q11EdgeS004G001082F00LogY = N3.frac (-10847608607) (1088664019169) := rfl
  have hInt4 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10847608607 : Int) * (-10847608607 : Int) * (1185189346633200799450561 : Int) = (117670612490660480449 : Int) * 1088664019169 * 1088664019169 := rfl
  have hBridge8 : (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) = N3.frac (117670612490660480449) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F00LogY ^ 2) = (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) := pow_two q11EdgeS004G001082F00LogY
  have hBridge10 : (q11EdgeS004G001082F00LogY ^ 2) = N3.frac (117670612490660480449) (1185189346633200799450561) := hBridge9.trans hBridge8
  have hInt11 : (1973108448932339974620044571334492854595819929119068514385926535661811564439600458114224591107841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2338507113426568260036201308719233908869488190021299604932112634933796430880005445678614714036383356625322362359098948801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (191722046471593303251155611016276312768958788792900198879497678374726460593043201 : Int) * (117670612490660480449 : Int) * (2338507113426568260036201308719233908869488190021299604932112634933796430880005445678614714036383356625322362359098948801 : Int) = (22560050636275256043082545859262141500335088062194820499677734409255210277700639017644854469672877249 : Int) * 1973108448932339974620044571334492854595819929119068514385926535661811564439600458114224591107841 * 1185189346633200799450561 := rfl
  have hBridge15 : (q11EdgeS004G001082F00LogP4 * (q11EdgeS004G001082F00LogY ^ 2)) = N3.frac (22560050636275256043082545859262141500335088062194820499677734409255210277700639017644854469672877249) (2338507113426568260036201308719233908869488190021299604932112634933796430880005445678614714036383356625322362359098948801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2338507113426568260036201308719233908869488190021299604932112634933796430880005445678614714036383356625322362359098948801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2338507113426568260036201308719233908869488190021299604932112634933796430880005445678614714036383356625322362359098948801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22560050636275256043082545859262141500335088062194820499677734409255210277700639017644854469672877249 : Int) * 2338507113426568260036201308719233908869488190021299604932112634933796430880005445678614714036383356625322362359098948801 = (22560050636275256043082545859262141500335088062194820499677734409255210277700639017644854469672877249 : Int) * 2338507113426568260036201308719233908869488190021299604932112634933796430880005445678614714036383356625322362359098948801 := rfl
  have hBridge19 : (q11EdgeS004G001082F00LogP4 * (q11EdgeS004G001082F00LogY ^ 2)) = q11EdgeS004G001082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F00LogY ^ 2) 4 q11EdgeS004G001082F00LogP4 q11EdgeS004G001082F00LogP5 q11EdgeS004G001082F00LogP4_exact hBridge19
theorem q11EdgeS004G001082F00LogP6_exact : (q11EdgeS004G001082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082F00LogP6 := by
  have hBridge1 : q11EdgeS004G001082F00LogP6 = N3.frac (2654654976190824063194806815686814653046665902543394594516459830521710472478704813110467075489282588233085438858541404801) (2771573717859126828879190119020843393490087782907967662696245153441107777707700671685249874136534278395447358339958485301555522353731273469727361) := rfl
  have hBridge2 : q11EdgeS004G001082F00LogP5 = N3.frac (22560050636275256043082545859262141500335088062194820499677734409255210277700639017644854469672877249) (2338507113426568260036201308719233908869488190021299604932112634933796430880005445678614714036383356625322362359098948801) := rfl
  have hBridge3 : q11EdgeS004G001082F00LogY = N3.frac (-10847608607) (1088664019169) := rfl
  have hInt4 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10847608607 : Int) * (-10847608607 : Int) * (1185189346633200799450561 : Int) = (117670612490660480449 : Int) * 1088664019169 * 1088664019169 := rfl
  have hBridge8 : (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) = N3.frac (117670612490660480449) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F00LogY ^ 2) = (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) := pow_two q11EdgeS004G001082F00LogY
  have hBridge10 : (q11EdgeS004G001082F00LogY ^ 2) = N3.frac (117670612490660480449) (1185189346633200799450561) := hBridge9.trans hBridge8
  have hInt11 : (2338507113426568260036201308719233908869488190021299604932112634933796430880005445678614714036383356625322362359098948801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2771573717859126828879190119020843393490087782907967662696245153441107777707700671685249874136534278395447358339958485301555522353731273469727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22560050636275256043082545859262141500335088062194820499677734409255210277700639017644854469672877249 : Int) * (117670612490660480449 : Int) * (2771573717859126828879190119020843393490087782907967662696245153441107777707700671685249874136534278395447358339958485301555522353731273469727361 : Int) = (2654654976190824063194806815686814653046665902543394594516459830521710472478704813110467075489282588233085438858541404801 : Int) * 2338507113426568260036201308719233908869488190021299604932112634933796430880005445678614714036383356625322362359098948801 * 1185189346633200799450561 := rfl
  have hBridge15 : (q11EdgeS004G001082F00LogP5 * (q11EdgeS004G001082F00LogY ^ 2)) = N3.frac (2654654976190824063194806815686814653046665902543394594516459830521710472478704813110467075489282588233085438858541404801) (2771573717859126828879190119020843393490087782907967662696245153441107777707700671685249874136534278395447358339958485301555522353731273469727361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2771573717859126828879190119020843393490087782907967662696245153441107777707700671685249874136534278395447358339958485301555522353731273469727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2771573717859126828879190119020843393490087782907967662696245153441107777707700671685249874136534278395447358339958485301555522353731273469727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2654654976190824063194806815686814653046665902543394594516459830521710472478704813110467075489282588233085438858541404801 : Int) * 2771573717859126828879190119020843393490087782907967662696245153441107777707700671685249874136534278395447358339958485301555522353731273469727361 = (2654654976190824063194806815686814653046665902543394594516459830521710472478704813110467075489282588233085438858541404801 : Int) * 2771573717859126828879190119020843393490087782907967662696245153441107777707700671685249874136534278395447358339958485301555522353731273469727361 := rfl
  have hBridge19 : (q11EdgeS004G001082F00LogP5 * (q11EdgeS004G001082F00LogY ^ 2)) = q11EdgeS004G001082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F00LogY ^ 2) 5 q11EdgeS004G001082F00LogP5 q11EdgeS004G001082F00LogP6 q11EdgeS004G001082F00LogP5_exact hBridge19
def q11EdgeS004G001082F00LogPositive : QI := ⟨((2264458037609 : Rat) / 1099511627776), ((2264458037611 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G001082F00LogPositive_exact : logPos q11EdgeS004G001082F00LogArgument q11EdgeS004G001082F00LogK = q11EdgeS004G001082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082F00LogArgument q11EdgeS004G001082F00LogK q11EdgeS004G001082F00LogDown q11EdgeS004G001082F00LogUp q11EdgeS004G001082F00LogY q11EdgeS004G001082F00LogH0 q11EdgeS004G001082F00LogP6 q11EdgeS004G001082F00LogPositive
    q11EdgeS004G001082F00LogDown_exact q11EdgeS004G001082F00LogUp_exact q11EdgeS004G001082F00LogY_exact q11EdgeS004G001082F00LogH0_exact q11EdgeS004G001082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F00LogDown = N3.frac (538908205281) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G001082F00LogUp = N3.frac (1077816410563) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G001082F00LogY = N3.frac (-10847608607) (1088664019169) := rfl
  have hBridge7 : q11EdgeS004G001082F00LogH0 = N3.frac (736654120754084799116412945184994587982216839062330315190664747741308200981535833228322712476381335962437830696469218760388) (736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315) := rfl
  have hBridge8 : q11EdgeS004G001082F00LogP6 = N3.frac (2654654976190824063194806815686814653046665902543394594516459830521710472478704813110467075489282588233085438858541404801) (2771573717859126828879190119020843393490087782907967662696245153441107777707700671685249874136534278395447358339958485301555522353731273469727361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (538908205281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 538908205280 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1088664019169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1088664019168 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-10847608607 : Int) * 1 < (0 : Int) * 1088664019169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10847608606 rfl
  have hBridge16 : q11EdgeS004G001082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G001082F00LogY) = N3.frac (10847608607) (1088664019169) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10847608607) (1088664019169))
  have hInt18 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (801942294181853275138150482029679569566413496356478676700963262910488601852150620096722656135347271734983489845524795548603778273406235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-10847608607 : Int) * (736654120754084799116412945184994587982216839062330315190664747741308200981535833228322712476381335962437830696469218760388 : Int) * (801942294181853275138150482029679569566413496356478676700963262910488601852150620096722656135347271734983489845524795548603778273406235 : Int) = (-7990935580674027597303067059154966499844314146352868136539277763650098650406993952606470052032380464200299240965428301935750739459516 : Int) * 1088664019169 * 736629740729369001911403412246558681293888779856709375553615480004145875727201715388763634921460757336976544143116168872315 := rfl
  have hBridge22 : (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogH0) = N3.frac (-7990935580674027597303067059154966499844314146352868136539277763650098650406993952606470052032380464200299240965428301935750739459516) (801942294181853275138150482029679569566413496356478676700963262910488601852150620096722656135347271734983489845524795548603778273406235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (801942294181853275138150482029679569566413496356478676700963262910488601852150620096722656135347271734983489845524795548603778273406235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (801942294181853275138150482029679569566413496356478676700963262910488601852150620096722656135347271734983489845524795548603778273406235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7990935580674027597303067059154966499844314146352868136539277763650098650406993952606470052032380464200299240965428301935750739459516 : Int) * (801942294181853275138150482029679569566413496356478676700963262910488601852150620096722656135347271734983489845524795548603778273406235 : Int) = (-15981871161348055194606134118309932999688628292705736273078555527300197300813987905212940104064760928400598481930856603871501478919032 : Int) * 1 * 801942294181853275138150482029679569566413496356478676700963262910488601852150620096722656135347271734983489845524795548603778273406235 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogH0)) = N3.frac (-15981871161348055194606134118309932999688628292705736273078555527300197300813987905212940104064760928400598481930856603871501478919032) (801942294181853275138150482029679569566413496356478676700963262910488601852150620096722656135347271734983489845524795548603778273406235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2771573717859126828879190119020843393490087782907967662696245153441107777707700671685249874136534278395447358339958485301555522353731273469727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3017312583107685047676536814518902843641039935903212418104377159950133504022971234918465044511530790978326885482142976460996845933220311099322048876907783009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10847608607 : Int) * (2654654976190824063194806815686814653046665902543394594516459830521710472478704813110467075489282588233085438858541404801 : Int) * (3017312583107685047676536814518902843641039935903212418104377159950133504022971234918465044511530790978326885482142976460996845933220311099322048876907783009 : Int) = (28796658168342963182334698331546553246802731817083150394474024660737067821622034954909429089867660540372454528728285998185198722207 : Int) * 1088664019169 * 2771573717859126828879190119020843393490087782907967662696245153441107777707700671685249874136534278395447358339958485301555522353731273469727361 := rfl
  have hBridge32 : ((-q11EdgeS004G001082F00LogY) * q11EdgeS004G001082F00LogP6) = N3.frac (28796658168342963182334698331546553246802731817083150394474024660737067821622034954909429089867660540372454528728285998185198722207) (3017312583107685047676536814518902843641039935903212418104377159950133504022971234918465044511530790978326885482142976460996845933220311099322048876907783009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1088664019169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-10847608607 : Int) * (-10847608607 : Int) * (1185189346633200799450561 : Int) = (117670612490660480449 : Int) * 1088664019169 * 1088664019169 := rfl
  have hBridge37 : (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) = N3.frac (117670612490660480449) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G001082F00LogY ^ 2) = (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogY) := pow_two q11EdgeS004G001082F00LogY
  have hBridge39 : (q11EdgeS004G001082F00LogY ^ 2) = N3.frac (117670612490660480449) (1185189346633200799450561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1185189346633200799450561 - (117670612490660480449 : Int) * 1) * (1185189346633200799450561 : Int) = (1185071676020710138970112 : Int) * 1 * 1185189346633200799450561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G001082F00LogY ^ 2)) = N3.frac (1185071676020710138970112) (1185189346633200799450561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3017312583107685047676536814518902843641039935903212418104377159950133504022971234918465044511530790978326885482142976460996845933220311099322048876907783009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1185189346633200799450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3017013011549149987024043633639140823007780507430062251181239317960863305699543533532912424357047352624018127644108160444863299929057249380668613985019363328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1185071676020710138970112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (28796658168342963182334698331546553246802731817083150394474024660737067821622034954909429089867660540372454528728285998185198722207 : Int) * 1185189346633200799450561 * (3017013011549149987024043633639140823007780507430062251181239317960863305699543533532912424357047352624018127644108160444863299929057249380668613985019363328 : Int) = (28796658168342963182334698331546553246802731817083150394474024660737067821622034954909429089867660540372454528728285998185198722207 : Int) * 3017312583107685047676536814518902843641039935903212418104377159950133504022971234918465044511530790978326885482142976460996845933220311099322048876907783009 * (1185071676020710138970112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G001082F00LogY) * q11EdgeS004G001082F00LogP6) / ((1 : Rat) - (q11EdgeS004G001082F00LogY ^ 2))) = N3.frac (28796658168342963182334698331546553246802731817083150394474024660737067821622034954909429089867660540372454528728285998185198722207) (3017013011549149987024043633639140823007780507430062251181239317960863305699543533532912424357047352624018127644108160444863299929057249380668613985019363328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3017013011549149987024043633639140823007780507430062251181239317960863305699543533532912424357047352624018127644108160444863299929057249380668613985019363328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1508506505774574993512021816819570411503890253715031125590619658980431652849771766766456212178523676312009063822054080222431649964528624690334306992509681664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (28796658168342963182334698331546553246802731817083150394474024660737067821622034954909429089867660540372454528728285998185198722207 : Int) * (1508506505774574993512021816819570411503890253715031125590619658980431652849771766766456212178523676312009063822054080222431649964528624690334306992509681664 : Int) = (28796658168342963182334698331546553246802731817083150394474024660737067821622034954909429089867660540372454528728285998185198722207 : Int) * 1 * 3017013011549149987024043633639140823007780507430062251181239317960863305699543533532912424357047352624018127644108160444863299929057249380668613985019363328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G001082F00LogY) * q11EdgeS004G001082F00LogP6) / ((1 : Rat) - (q11EdgeS004G001082F00LogY ^ 2)))) = N3.frac (28796658168342963182334698331546553246802731817083150394474024660737067821622034954909429089867660540372454528728285998185198722207) (1508506505774574993512021816819570411503890253715031125590619658980431652849771766766456212178523676312009063822054080222431649964528624690334306992509681664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G001082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G001082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G001082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G001082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1077816410563 : Int) * 549755813888 - (538908205281 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G001082F00LogUp - q11EdgeS004G001082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077816410562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (538908205281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1077816410562 : Int) = (1 : Int) * 1099511627776 * (538908205281 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G001082F00LogUp - q11EdgeS004G001082F00LogDown) / q11EdgeS004G001082F00LogDown) = N3.frac (1) (1077816410562) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (801942294181853275138150482029679569566413496356478676700963262910488601852150620096722656135347271734983489845524795548603778273406235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1508506505774574993512021816819570411503890253715031125590619658980431652849771766766456212178523676312009063822054080222431649964528624690334306992509681664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15981871161348055194606134118309932999688628292705736273078555527300197300813987905212940104064760928400598481930856603871501478919032 : Int) * 1508506505774574993512021816819570411503890253715031125590619658980431652849771766766456212178523676312009063822054080222431649964528624690334306992509681664 - (28796658168342963182334698331546553246802731817083150394474024660737067821622034954909429089867660540372454528728285998185198722207 : Int) * 801942294181853275138150482029679569566413496356478676700963262910488601852150620096722656135347271734983489845524795548603778273406235) * (158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720 : Int) = (-3156610473854298826927726524425095842940328016802324250907719621003027188325148473822883089349819768580647690887306739317958120355451051824736357156451826999 : Int) * 801942294181853275138150482029679569566413496356478676700963262910488601852150620096722656135347271734983489845524795548603778273406235 * 1508506505774574993512021816819570411503890253715031125590619658980431652849771766766456212178523676312009063822054080222431649964528624690334306992509681664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F00LogY) * q11EdgeS004G001082F00LogP6) / ((1 : Rat) - (q11EdgeS004G001082F00LogY ^ 2))))) = N3.frac (-3156610473854298826927726524425095842940328016802324250907719621003027188325148473822883089349819768580647690887306739317958120355451051824736357156451826999) (158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G001082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (15105551062233960563541630817990769692221496261604143923474794787687809328959086943671980121492861367488951845294540254912884068133879241226682876035072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3156610473854298826927726524425095842940328016802324250907719621003027188325148473822883089349819768580647690887306739317958120355451051824736357156451826999 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720) * (15105551062233960563541630817990769692221496261604143923474794787687809328959086943671980121492861367488951845294540254912884068133879241226682876035072000000000000000000000 : Int) = (31110072555193889452677619767961713360620441650373808523117935250930884053435551106088983480023717768107633313447999216083012350116194452772185294652032586045358514311384697 : Int) * 158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F00LogY) * q11EdgeS004G001082F00LogP6) / ((1 : Rat) - (q11EdgeS004G001082F00LogY ^ 2))))) + ((q11EdgeS004G001082F00LogK : Rat) * L2.lo)) = N3.frac (31110072555193889452677619767961713360620441650373808523117935250930884053435551106088983480023717768107633313447999216083012350116194452772185294652032586045358514311384697) (15105551062233960563541630817990769692221496261604143923474794787687809328959086943671980121492861367488951845294540254912884068133879241226682876035072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (801942294181853275138150482029679569566413496356478676700963262910488601852150620096722656135347271734983489845524795548603778273406235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1508506505774574993512021816819570411503890253715031125590619658980431652849771766766456212178523676312009063822054080222431649964528624690334306992509681664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15981871161348055194606134118309932999688628292705736273078555527300197300813987905212940104064760928400598481930856603871501478919032 : Int) * 1508506505774574993512021816819570411503890253715031125590619658980431652849771766766456212178523676312009063822054080222431649964528624690334306992509681664 + (28796658168342963182334698331546553246802731817083150394474024660737067821622034954909429089867660540372454528728285998185198722207 : Int) * 801942294181853275138150482029679569566413496356478676700963262910488601852150620096722656135347271734983489845524795548603778273406235) * (158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720 : Int) = (-3156610473854298826927720477126880490918059726515674626131537792429345600863565634277704334565577227953307159907197867109244642140000018884676738264720163529 : Int) * 801942294181853275138150482029679569566413496356478676700963262910488601852150620096722656135347271734983489845524795548603778273406235 * 1508506505774574993512021816819570411503890253715031125590619658980431652849771766766456212178523676312009063822054080222431649964528624690334306992509681664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F00LogY) * q11EdgeS004G001082F00LogP6) / ((1 : Rat) - (q11EdgeS004G001082F00LogY ^ 2))))) = N3.frac (-3156610473854298826927720477126880490918059726515674626131537792429345600863565634277704334565577227953307159907197867109244642140000018884676738264720163529) (158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1077816410562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3156610473854298826927720477126880490918059726515674626131537792429345600863565634277704334565577227953307159907197867109244642140000018884676738264720163529 : Int) * 1077816410562 + (1 : Int) * 158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720) * (158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720 : Int) = (-3156610473707341347384668919008956386288977723202731570478669906598860507065251039276712251767431343584941494554469151675154953016230862355767292895227232969 : Int) * 158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720 * 1077816410562 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F00LogY) * q11EdgeS004G001082F00LogP6) / ((1 : Rat) - (q11EdgeS004G001082F00LogY ^ 2))))) + ((q11EdgeS004G001082F00LogUp - q11EdgeS004G001082F00LogDown) / q11EdgeS004G001082F00LogDown)) = N3.frac (-3156610473707341347384668919008956386288977723202731570478669906598860507065251039276712251767431343584941494554469151675154953016230862355767292895227232969) (158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G001082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15105551062233960563541630817990769692221496261604143923474794787687809328959086943671980121492861367488951845294540254912884068133879241226682876035072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3156610473707341347384668919008956386288977723202731570478669906598860507065251039276712251767431343584941494554469151675154953016230862355767292895227232969 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720) * (15105551062233960563541630817990769692221496261604143923474794787687809328959086943671980121492861367488951845294540254912884068133879241226682876035072000000000000000000000 : Int) = (31110072555207904410107337514194235426699356022426741010610761249649565530583697032290327665684086356700843524550396423884934768943553387626600714612059433008044605419958663 : Int) * 158393183106330374318762290766054893207908476640078268187015064192945323549226035510477902278744986012760951701315678423355323246275505592485102234213516574720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F00LogY) * q11EdgeS004G001082F00LogP6) / ((1 : Rat) - (q11EdgeS004G001082F00LogY ^ 2))))) + ((q11EdgeS004G001082F00LogUp - q11EdgeS004G001082F00LogDown) / q11EdgeS004G001082F00LogDown)) + ((q11EdgeS004G001082F00LogK : Rat) * L2.hi)) = N3.frac (31110072555207904410107337514194235426699356022426741010610761249649565530583697032290327665684086356700843524550396423884934768943553387626600714612059433008044605419958663) (15105551062233960563541630817990769692221496261604143923474794787687809328959086943671980121492861367488951845294540254912884068133879241226682876035072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15105551062233960563541630817990769692221496261604143923474794787687809328959086943671980121492861367488951845294540254912884068133879241226682876035072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2264458037609 : Int) * 15105551062233960563541630817990769692221496261604143923474794787687809328959086943671980121492861367488951845294540254912884068133879241226682876035072000000000000000000000 ≤ (31110072555193889452677619767961713360620441650373808523117935250930884053435551106088983480023717768107633313447999216083012350116194452772185294652032586045358514311384697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1837226048790359753843081258346759984684644795807841269668837276786606647669864707068846572917516056160062963920789640803348229330773624603180410704074640011579927006543872 rfl
  have hInt115 : (31110072555193889452677619767961713360620441650373808523117935250930884053435551106088983480023717768107633313447999216083012350116194452772185294652032586045358514311384697 : Int) * 1099511627776 < ((2264458037609 : Int)+1) * 15105551062233960563541630817990769692221496261604143923474794787687809328959086943671980121492861367488951845294540254912884068133879241226682876035072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13268325013443600809698549559644009707536851465796302653805957510901202681289222236603133548575345311328888881373750614109535838803105616623502465330997359988420072993456127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F00LogY) * q11EdgeS004G001082F00LogP6) / ((1 : Rat) - (q11EdgeS004G001082F00LogY ^ 2))))) + ((q11EdgeS004G001082F00LogK : Rat) * L2.lo))) = N3.frac (2264458037609) 1099511627776 := root129_rdn_cert (2264458037609 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15105551062233960563541630817990769692221496261604143923474794787687809328959086943671980121492861367488951845294540254912884068133879241226682876035072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2264458037611 : Int)-1) * 15105551062233960563541630817990769692221496261604143923474794787687809328959086943671980121492861367488951845294540254912884068133879241226682876035072000000000000000000000 < (31110072555207904410107337514194235426699356022426741010610761249649565530583697032290327665684086356700843524550396423884934768943553387626600714612059433008044605419958663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2141283643316703466655878704621765179303830691673572319704403728716870936733891658061890787684879799212452484635295092827115745992734364540256891272828208114381633762623487 rfl
  have hInt119 : (31110072555207904410107337514194235426699356022426741010610761249649565530583697032290327665684086356700843524550396423884934768943553387626600714612059433008044605419958663 : Int) * 1099511627776 ≤ (2264458037611 : Int) * 15105551062233960563541630817990769692221496261604143923474794787687809328959086943671980121492861367488951845294540254912884068133879241226682876035072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12964267418917257096885752113369004512917665569930571603770391058970938392225195285610089333807981568276499360659245162085768322141144876686425984762243791885618366237376512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F00LogY) * q11EdgeS004G001082F00LogP6) / ((1 : Rat) - (q11EdgeS004G001082F00LogY ^ 2))))) + ((q11EdgeS004G001082F00LogUp - q11EdgeS004G001082F00LogDown) / q11EdgeS004G001082F00LogDown)) + ((q11EdgeS004G001082F00LogK : Rat) * L2.hi))) = N3.frac (2264458037611) 1099511627776 := root129_rup_cert (2264458037611 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G001082F00LogPositive.lo = N3.frac (2264458037609) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G001082F00LogPositive.hi = N3.frac (2264458037611) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2264458037609 : Int) * 1099511627776 = (2264458037609 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F00LogY) * q11EdgeS004G001082F00LogP6) / ((1 : Rat) - (q11EdgeS004G001082F00LogY ^ 2))))) + ((q11EdgeS004G001082F00LogK : Rat) * L2.lo))) = q11EdgeS004G001082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2264458037611 : Int) * 1099511627776 = (2264458037611 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G001082F00LogY * q11EdgeS004G001082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F00LogY) * q11EdgeS004G001082F00LogP6) / ((1 : Rat) - (q11EdgeS004G001082F00LogY ^ 2))))) + ((q11EdgeS004G001082F00LogUp - q11EdgeS004G001082F00LogDown) / q11EdgeS004G001082F00LogDown)) + ((q11EdgeS004G001082F00LogK : Rat) * L2.hi))) = q11EdgeS004G001082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G001082F00LogValue : QI := ⟨((2264458037609 : Rat) / 1099511627776), ((2264458037611 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G001082F00LogValue_exact : logI q11EdgeS004G001082F00LogArgument = q11EdgeS004G001082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082F00LogArgument q11EdgeS004G001082F00LogK q11EdgeS004G001082F00LogPositive q11EdgeS004G001082F00LogValue q11EdgeS004G001082F00LogK_exact q11EdgeS004G001082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F00LogArgument = N3.frac (223519466968102938097903238039040440289822441) (28502332419199200701929519139095086025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt7 : (0 : Int) * 28502332419199200701929519139095086025000000 < (223519466968102938097903238039040440289822441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223519466968102938097903238039040440289822440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082F00LogPositive.lo = N3.frac (2264458037609) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G001082F00LogPositive.hi = N3.frac (2264458037611) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G001082F00LogValue.lo = N3.frac (2264458037609) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G001082F00LogValue.hi = N3.frac (2264458037611) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2264458037609 : Int) * 1099511627776 = (2264458037609 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G001082F00LogPositive.lo = q11EdgeS004G001082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2264458037611 : Int) * 1099511627776 = (2264458037611 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G001082F00LogPositive.hi = q11EdgeS004G001082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082F00AtanMagnitude : Rat := ((4883499132967402521743 : Rat) / 993444788650000000000)
def q11EdgeS004G001082F00AtanReduced : Rat := ((993444788650000000000 : Rat) / 4883499132967402521743)
def q11EdgeS004G001082F00AtanRatio : Rat := ((-909719978367402521743 : Rat) / 20527441320519610086972)
def q11EdgeS004G001082F00AtanDown : Rat := ((-12181835995 : Rat) / 274877906944)
def q11EdgeS004G001082F00AtanUp : Rat := ((-48727343979 : Rat) / 1099511627776)
def q11EdgeS004G001082F00AtanIndex : Nat := 1
theorem q11EdgeS004G001082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082F00AtanArgument = q11EdgeS004G001082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082F00AtanArgument = N3.frac (4883499132967402521743) (993444788650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt5 : (0 : Int) * 993444788650000000000 ≤ (4883499132967402521743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883499132967402521743 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082F00AtanMagnitude = N3.frac (4883499132967402521743) (993444788650000000000) := rfl
  have hInt8 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4883499132967402521743 : Int) * 993444788650000000000 = (4883499132967402521743 : Int) * 993444788650000000000 := rfl
  have hBridge11 : q11EdgeS004G001082F00AtanArgument = q11EdgeS004G001082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082F00AtanMagnitude = q11EdgeS004G001082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G001082F00AtanMagnitude = N3.frac (4883499132967402521743) (993444788650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt5 : (1 : Int) * 993444788650000000000 < (4883499132967402521743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3890054344317402521742 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G001082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4883499132967402521743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4883499132967402521743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 993444788650000000000 * (4883499132967402521743 : Int) = (993444788650000000000 : Int) * 1 * (4883499132967402521743 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G001082F00AtanMagnitude) = N3.frac (993444788650000000000) (4883499132967402521743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G001082F00AtanReduced = N3.frac (993444788650000000000) (4883499132967402521743) := rfl
  have hInt14 : (4883499132967402521743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4883499132967402521743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (993444788650000000000 : Int) * 4883499132967402521743 = (993444788650000000000 : Int) * 4883499132967402521743 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G001082F00AtanMagnitude) = q11EdgeS004G001082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G001082F00AtanIndex_exact : atIdx q11EdgeS004G001082F00AtanReduced = q11EdgeS004G001082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G001082F00AtanReduced = N3.frac (993444788650000000000) (4883499132967402521743) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4883499132967402521743 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4883499132967402521742 rfl
  have hInt12 : (1 : Int) * 4883499132967402521743 ≤ (993444788650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3064059176232597478257 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4883499132967402521743 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4883499132967402521742 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (993444788650000000000 : Int) * 8 < (3 : Int) * 4883499132967402521743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6702939089702207565228 rfl
  have hBridge25 : q11EdgeS004G001082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G001082F00AtanIndex]
theorem q11EdgeS004G001082F00AtanRatio_exact : (q11EdgeS004G001082F00AtanReduced - (q11EdgeS004G001082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082F00AtanReduced * ((q11EdgeS004G001082F00AtanIndex : Rat) / 4)) = q11EdgeS004G001082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G001082F00AtanReduced = N3.frac (993444788650000000000) (4883499132967402521743) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G001082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G001082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G001082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4883499132967402521743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19533996531869610086972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((993444788650000000000 : Int) * 4 - (1 : Int) * 4883499132967402521743) * (19533996531869610086972 : Int) = (-909719978367402521743 : Int) * 4883499132967402521743 * 4 := rfl
  have hBridge16 : (q11EdgeS004G001082F00AtanReduced - ((q11EdgeS004G001082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-909719978367402521743) (19533996531869610086972) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4883499132967402521743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4883499132967402521743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (993444788650000000000 : Int) * (1 : Int) * (4883499132967402521743 : Int) = (248361197162500000000 : Int) * 4883499132967402521743 * 4 := rfl
  have hBridge22 : (q11EdgeS004G001082F00AtanReduced * ((q11EdgeS004G001082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (248361197162500000000) (4883499132967402521743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4883499132967402521743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4883499132967402521743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4883499132967402521743 + (248361197162500000000 : Int) * 1) * (4883499132967402521743 : Int) = (5131860330129902521743 : Int) * 1 * 4883499132967402521743 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082F00AtanReduced * ((q11EdgeS004G001082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5131860330129902521743) (4883499132967402521743) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19533996531869610086972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4883499132967402521743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20527441320519610086972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5131860330129902521743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-909719978367402521743 : Int) * 4883499132967402521743 * (20527441320519610086972 : Int) = (-909719978367402521743 : Int) * 19533996531869610086972 * (5131860330129902521743 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082F00AtanReduced - ((q11EdgeS004G001082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082F00AtanReduced * ((q11EdgeS004G001082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-909719978367402521743) (20527441320519610086972) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082F00AtanRatio = N3.frac (-909719978367402521743) (20527441320519610086972) := rfl
  have hInt35 : (20527441320519610086972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20527441320519610086972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-909719978367402521743 : Int) * 20527441320519610086972 = (-909719978367402521743 : Int) * 20527441320519610086972 := rfl
  have hBridge38 : ((q11EdgeS004G001082F00AtanReduced - ((q11EdgeS004G001082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082F00AtanReduced * ((q11EdgeS004G001082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082F00AtanDown_exact : rdn q11EdgeS004G001082F00AtanRatio = q11EdgeS004G001082F00AtanDown := by
  have hBridge1 : q11EdgeS004G001082F00AtanRatio = N3.frac (-909719978367402521743) (20527441320519610086972) := rfl
  have hInt2 : 0 < (20527441320519610086972 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-48727343980 : Int) * 20527441320519610086972 ≤ (-909719978367402521743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19134219384709197894992 rfl
  have hInt4 : (-909719978367402521743 : Int) * 1099511627776 < ((-48727343980 : Int)+1) * 20527441320519610086972 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1393221935810412191979 rfl
  have hBridge5 : (rdn q11EdgeS004G001082F00AtanRatio) = N3.frac (-48727343980) 1099511627776 := root129_rdn_cert (-48727343980 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082F00AtanDown = N3.frac (-12181835995) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-48727343980 : Int) * 274877906944 = (-12181835995 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082F00AtanRatio) = q11EdgeS004G001082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082F00AtanUp_exact : rup q11EdgeS004G001082F00AtanRatio = q11EdgeS004G001082F00AtanUp := by
  have hBridge1 : q11EdgeS004G001082F00AtanRatio = N3.frac (-909719978367402521743) (20527441320519610086972) := rfl
  have hInt2 : 0 < (20527441320519610086972 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-48727343979 : Int)-1) * 20527441320519610086972 < (-909719978367402521743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19134219384709197894991 rfl
  have hInt4 : (-909719978367402521743 : Int) * 1099511627776 ≤ (-48727343979 : Int) * 20527441320519610086972 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1393221935810412191980 rfl
  have hBridge5 : (rup q11EdgeS004G001082F00AtanRatio) = N3.frac (-48727343979) 1099511627776 := root129_rup_cert (-48727343979 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082F00AtanUp = N3.frac (-48727343979) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-48727343979 : Int) * 1099511627776 = (-48727343979 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082F00AtanRatio) = q11EdgeS004G001082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082F00AtanH0 : Rat := ((243640491889617285242643068203743225794661469250756299254089331207014623195191190933161628277117822732496609956217599 : Rat) / (99 * 2 ^ 380))
def q11EdgeS004G001082F00AtanH1 : Rat := ((1074289324177116195473060547611612379121295519525795360390496443396403919113067996735913427433 : Rat) / (99 * 2 ^ 304))
def q11EdgeS004G001082F00AtanH2 : Rat := ((42644737899147409537167474676958009866280105503338241442803360947471019 : Rat) / (495 * 2 ^ 228))
def q11EdgeS004G001082F00AtanH3 : Rat := ((564328105789871270694560109061899087813985785679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G001082F00AtanH4 : Rat := ((829800926831175858850271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G001082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082F00AtanP1 : Rat := ((148397128209077640025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G001082F00AtanP2 : Rat := ((22021707660701426661169155958423482000625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G001082F00AtanP3 : Rat := ((3267958175107936849040049588881994571760792841233740575015625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G001082F00AtanP4 : Rat := ((484955608293395901354886052011696980113310463920654154097452293952353352500390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G001082F00AtanP5 : Rat := ((71966019579626307226907931734081730012483395715683005235999631932449015836810206363803604765634765625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G001082F00AtanP6 : Rat := ((10679550634254796841419992276165300996039554043374104701164506203575045172814221755269906573644606582689885017968994140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G001082F00AtanH6_exact : hsum (-q11EdgeS004G001082F00AtanDown ^ 2) 6 0 = q11EdgeS004G001082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G001082F00AtanDown = N3.frac (-12181835995) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12181835995 : Int) * (-12181835995 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (148397128209077640025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F00AtanDown ^ 2) = (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) := pow_two q11EdgeS004G001082F00AtanDown
  have hBridge8 : (q11EdgeS004G001082F00AtanDown ^ 2) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F00AtanDown ^ 2)) = N3.frac (-148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082F00AtanH5_exact : hsum (-q11EdgeS004G001082F00AtanDown ^ 2) 5 1 = q11EdgeS004G001082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G001082F00AtanDown = N3.frac (-12181835995) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12181835995 : Int) * (-12181835995 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (148397128209077640025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F00AtanDown ^ 2) = (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) := pow_two q11EdgeS004G001082F00AtanDown
  have hBridge8 : (q11EdgeS004G001082F00AtanDown ^ 2) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F00AtanDown ^ 2)) = N3.frac (-148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-148397128209077640025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH6)) = q11EdgeS004G001082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F00AtanDown ^ 2) 5 0 q11EdgeS004G001082F00AtanH6 q11EdgeS004G001082F00AtanH5 q11EdgeS004G001082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4f5f14a5c147b608 : q11EdgeS004G001082F00AtanH4 = N3.frac (829800926831175858850271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F00AtanH4_exact : hsum (-q11EdgeS004G001082F00AtanDown ^ 2) 4 2 = q11EdgeS004G001082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G001082F00AtanDown = N3.frac (-12181835995) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12181835995 : Int) * (-12181835995 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (148397128209077640025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F00AtanDown ^ 2) = (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) := pow_two q11EdgeS004G001082F00AtanDown
  have hBridge8 : (q11EdgeS004G001082F00AtanDown ^ 2) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F00AtanDown ^ 2)) = N3.frac (-148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F00AtanH4 = N3.frac (829800926831175858850271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4f5f14a5c147b608
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-148397128209077640025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-148397128209077640025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH5) = N3.frac (-148397128209077640025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-148397128209077640025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829800926831175858850271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH5)) = N3.frac (829800926831175858850271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829800926831175858850271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829800926831175858850271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH5)) = q11EdgeS004G001082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F00AtanDown ^ 2) 4 1 q11EdgeS004G001082F00AtanH5 q11EdgeS004G001082F00AtanH4 q11EdgeS004G001082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_419492b0ec872750 : q11EdgeS004G001082F00AtanH3 = N3.frac (564328105789871270694560109061899087813985785679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F00AtanH3_exact : hsum (-q11EdgeS004G001082F00AtanDown ^ 2) 3 3 = q11EdgeS004G001082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G001082F00AtanDown = N3.frac (-12181835995) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12181835995 : Int) * (-12181835995 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (148397128209077640025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F00AtanDown ^ 2) = (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) := pow_two q11EdgeS004G001082F00AtanDown
  have hBridge8 : (q11EdgeS004G001082F00AtanDown ^ 2) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F00AtanDown ^ 2)) = N3.frac (-148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F00AtanH3 = N3.frac (564328105789871270694560109061899087813985785679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_419492b0ec872750
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F00AtanH4 = N3.frac (829800926831175858850271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4f5f14a5c147b608
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-148397128209077640025 : Int) * (829800926831175858850271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-123140074526977457788733548585855170511696775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH4) = N3.frac (-123140074526977457788733548585855170511696775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-123140074526977457788733548585855170511696775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564328105789871270694560109061899087813985785679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH4)) = N3.frac (564328105789871270694560109061899087813985785679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564328105789871270694560109061899087813985785679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564328105789871270694560109061899087813985785679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH4)) = q11EdgeS004G001082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F00AtanDown ^ 2) 3 2 q11EdgeS004G001082F00AtanH4 q11EdgeS004G001082F00AtanH3 q11EdgeS004G001082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_61ec8dd9d67b6d77 : q11EdgeS004G001082F00AtanH2 = N3.frac (42644737899147409537167474676958009866280105503338241442803360947471019) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F00AtanH2_exact : hsum (-q11EdgeS004G001082F00AtanDown ^ 2) 2 4 = q11EdgeS004G001082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G001082F00AtanDown = N3.frac (-12181835995) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12181835995 : Int) * (-12181835995 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (148397128209077640025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F00AtanDown ^ 2) = (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) := pow_two q11EdgeS004G001082F00AtanDown
  have hBridge8 : (q11EdgeS004G001082F00AtanDown ^ 2) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F00AtanDown ^ 2)) = N3.frac (-148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F00AtanH2 = N3.frac (42644737899147409537167474676958009866280105503338241442803360947471019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_61ec8dd9d67b6d77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F00AtanH3 = N3.frac (564328105789871270694560109061899087813985785679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_419492b0ec872750
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-148397128209077640025 : Int) * (564328105789871270694560109061899087813985785679 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-11963524323840779517015444176217024152226252393205073452951537457425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH3) = N3.frac (-11963524323840779517015444176217024152226252393205073452951537457425) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-11963524323840779517015444176217024152226252393205073452951537457425 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42644737899147409537167474676958009866280105503338241442803360947471019 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH3)) = N3.frac (42644737899147409537167474676958009866280105503338241442803360947471019) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42644737899147409537167474676958009866280105503338241442803360947471019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42644737899147409537167474676958009866280105503338241442803360947471019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH3)) = q11EdgeS004G001082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F00AtanDown ^ 2) 2 3 q11EdgeS004G001082F00AtanH3 q11EdgeS004G001082F00AtanH2 q11EdgeS004G001082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7a00346dcf61f59d : q11EdgeS004G001082F00AtanH1 = N3.frac (1074289324177116195473060547611612379121295519525795360390496443396403919113067996735913427433) (((99 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F00AtanH1_exact : hsum (-q11EdgeS004G001082F00AtanDown ^ 2) 1 5 = q11EdgeS004G001082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G001082F00AtanDown = N3.frac (-12181835995) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12181835995 : Int) * (-12181835995 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (148397128209077640025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F00AtanDown ^ 2) = (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) := pow_two q11EdgeS004G001082F00AtanDown
  have hBridge8 : (q11EdgeS004G001082F00AtanDown ^ 2) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F00AtanDown ^ 2)) = N3.frac (-148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F00AtanH1 = N3.frac (1074289324177116195473060547611612379121295519525795360390496443396403919113067996735913427433) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7a00346dcf61f59d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F00AtanH2 = N3.frac (42644737899147409537167474676958009866280105503338241442803360947471019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_61ec8dd9d67b6d77
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-148397128209077640025 : Int) * (42644737899147409537167474676958009866280105503338241442803360947471019 : Int) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (-1265671327492458076678775868539289913879792329818979945385713862709407161973784128920387095 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH2) = N3.frac (-1265671327492458076678775868539289913879792329818979945385713862709407161973784128920387095) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 304 : Nat) : Int) + (-1265671327492458076678775868539289913879792329818979945385713862709407161973784128920387095 : Int) * 3) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (1074289324177116195473060547611612379121295519525795360390496443396403919113067996735913427433 : Int) * 3 * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH2)) = N3.frac (1074289324177116195473060547611612379121295519525795360390496443396403919113067996735913427433) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (1074289324177116195473060547611612379121295519525795360390496443396403919113067996735913427433 : Int) * ((99 * 2 ^ 304 : Nat) : Int) = (1074289324177116195473060547611612379121295519525795360390496443396403919113067996735913427433 : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH2)) = q11EdgeS004G001082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F00AtanDown ^ 2) 1 4 q11EdgeS004G001082F00AtanH2 q11EdgeS004G001082F00AtanH1 q11EdgeS004G001082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bcd25d6826f40b67 : q11EdgeS004G001082F00AtanH0 = N3.frac (243640491889617285242643068203743225794661469250756299254089331207014623195191190933161628277117822732496609956217599) (((99 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F00AtanH0_exact : hsum (-q11EdgeS004G001082F00AtanDown ^ 2) 0 6 = q11EdgeS004G001082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G001082F00AtanDown = N3.frac (-12181835995) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12181835995 : Int) * (-12181835995 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (148397128209077640025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F00AtanDown ^ 2) = (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) := pow_two q11EdgeS004G001082F00AtanDown
  have hBridge8 : (q11EdgeS004G001082F00AtanDown ^ 2) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F00AtanDown ^ 2)) = N3.frac (-148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F00AtanH0 = N3.frac (243640491889617285242643068203743225794661469250756299254089331207014623195191190933161628277117822732496609956217599) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bcd25d6826f40b67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F00AtanH1 = N3.frac (1074289324177116195473060547611612379121295519525795360390496443396403919113067996735913427433) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7a00346dcf61f59d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-148397128209077640025 : Int) * (1074289324177116195473060547611612379121295519525795360390496443396403919113067996735913427433 : Int) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (-159421450573554883333492415895384624269417485248652003840734231755780265947799724964144174982592794994400733805825 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH1) = N3.frac (-159421450573554883333492415895384624269417485248652003840734231755780265947799724964144174982592794994400733805825) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 380 : Nat) : Int) + (-159421450573554883333492415895384624269417485248652003840734231755780265947799724964144174982592794994400733805825 : Int) * 1) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (243640491889617285242643068203743225794661469250756299254089331207014623195191190933161628277117822732496609956217599 : Int) * 1 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH1)) = N3.frac (243640491889617285242643068203743225794661469250756299254089331207014623195191190933161628277117822732496609956217599) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (243640491889617285242643068203743225794661469250756299254089331207014623195191190933161628277117822732496609956217599 : Int) * ((99 * 2 ^ 380 : Nat) : Int) = (243640491889617285242643068203743225794661469250756299254089331207014623195191190933161628277117822732496609956217599 : Int) * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082F00AtanDown ^ 2)) * q11EdgeS004G001082F00AtanH1)) = q11EdgeS004G001082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F00AtanDown ^ 2) 0 5 q11EdgeS004G001082F00AtanH1 q11EdgeS004G001082F00AtanH0 q11EdgeS004G001082F00AtanH1_exact hBridge33
theorem q11EdgeS004G001082F00AtanP0_exact : (q11EdgeS004G001082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G001082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_29db9e7cb3032959 : q11EdgeS004G001082F00AtanP1 = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F00AtanP1_exact : (q11EdgeS004G001082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G001082F00AtanP1 = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_29db9e7cb3032959
  have hBridge2 : q11EdgeS004G001082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082F00AtanDown = N3.frac (-12181835995) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12181835995 : Int) * (-12181835995 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (148397128209077640025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F00AtanDown ^ 2) = (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) := pow_two q11EdgeS004G001082F00AtanDown
  have hBridge10 : (q11EdgeS004G001082F00AtanDown ^ 2) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (148397128209077640025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (148397128209077640025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F00AtanP0 * (q11EdgeS004G001082F00AtanDown ^ 2)) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148397128209077640025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (148397128209077640025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F00AtanP0 * (q11EdgeS004G001082F00AtanDown ^ 2)) = q11EdgeS004G001082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F00AtanDown ^ 2) 0 q11EdgeS004G001082F00AtanP0 q11EdgeS004G001082F00AtanP1 q11EdgeS004G001082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4b57d47d1e034766 : q11EdgeS004G001082F00AtanP2 = N3.frac (22021707660701426661169155958423482000625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F00AtanP2_exact : (q11EdgeS004G001082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G001082F00AtanP2 = N3.frac (22021707660701426661169155958423482000625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4b57d47d1e034766
  have hBridge2 : q11EdgeS004G001082F00AtanP1 = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_29db9e7cb3032959
  have hBridge3 : q11EdgeS004G001082F00AtanDown = N3.frac (-12181835995) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12181835995 : Int) * (-12181835995 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (148397128209077640025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F00AtanDown ^ 2) = (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) := pow_two q11EdgeS004G001082F00AtanDown
  have hBridge10 : (q11EdgeS004G001082F00AtanDown ^ 2) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (148397128209077640025 : Int) * (148397128209077640025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (22021707660701426661169155958423482000625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F00AtanP1 * (q11EdgeS004G001082F00AtanDown ^ 2)) = N3.frac (22021707660701426661169155958423482000625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22021707660701426661169155958423482000625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (22021707660701426661169155958423482000625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F00AtanP1 * (q11EdgeS004G001082F00AtanDown ^ 2)) = q11EdgeS004G001082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F00AtanDown ^ 2) 1 q11EdgeS004G001082F00AtanP1 q11EdgeS004G001082F00AtanP2 q11EdgeS004G001082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f3207d0496262da0 : q11EdgeS004G001082F00AtanP3 = N3.frac (3267958175107936849040049588881994571760792841233740575015625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F00AtanP3_exact : (q11EdgeS004G001082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G001082F00AtanP3 = N3.frac (3267958175107936849040049588881994571760792841233740575015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f3207d0496262da0
  have hBridge2 : q11EdgeS004G001082F00AtanP2 = N3.frac (22021707660701426661169155958423482000625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4b57d47d1e034766
  have hBridge3 : q11EdgeS004G001082F00AtanDown = N3.frac (-12181835995) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12181835995 : Int) * (-12181835995 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (148397128209077640025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F00AtanDown ^ 2) = (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) := pow_two q11EdgeS004G001082F00AtanDown
  have hBridge10 : (q11EdgeS004G001082F00AtanDown ^ 2) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22021707660701426661169155958423482000625 : Int) * (148397128209077640025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3267958175107936849040049588881994571760792841233740575015625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F00AtanP2 * (q11EdgeS004G001082F00AtanDown ^ 2)) = N3.frac (3267958175107936849040049588881994571760792841233740575015625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3267958175107936849040049588881994571760792841233740575015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3267958175107936849040049588881994571760792841233740575015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F00AtanP2 * (q11EdgeS004G001082F00AtanDown ^ 2)) = q11EdgeS004G001082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F00AtanDown ^ 2) 2 q11EdgeS004G001082F00AtanP2 q11EdgeS004G001082F00AtanP3 q11EdgeS004G001082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4810cae5a9b5e080 : q11EdgeS004G001082F00AtanP4 = N3.frac (484955608293395901354886052011696980113310463920654154097452293952353352500390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F00AtanP4_exact : (q11EdgeS004G001082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G001082F00AtanP4 = N3.frac (484955608293395901354886052011696980113310463920654154097452293952353352500390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4810cae5a9b5e080
  have hBridge2 : q11EdgeS004G001082F00AtanP3 = N3.frac (3267958175107936849040049588881994571760792841233740575015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f3207d0496262da0
  have hBridge3 : q11EdgeS004G001082F00AtanDown = N3.frac (-12181835995) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12181835995 : Int) * (-12181835995 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (148397128209077640025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F00AtanDown ^ 2) = (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) := pow_two q11EdgeS004G001082F00AtanDown
  have hBridge10 : (q11EdgeS004G001082F00AtanDown ^ 2) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3267958175107936849040049588881994571760792841233740575015625 : Int) * (148397128209077640025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (484955608293395901354886052011696980113310463920654154097452293952353352500390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F00AtanP3 * (q11EdgeS004G001082F00AtanDown ^ 2)) = N3.frac (484955608293395901354886052011696980113310463920654154097452293952353352500390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (484955608293395901354886052011696980113310463920654154097452293952353352500390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (484955608293395901354886052011696980113310463920654154097452293952353352500390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F00AtanP3 * (q11EdgeS004G001082F00AtanDown ^ 2)) = q11EdgeS004G001082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F00AtanDown ^ 2) 3 q11EdgeS004G001082F00AtanP3 q11EdgeS004G001082F00AtanP4 q11EdgeS004G001082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bd037f018d583d95 : q11EdgeS004G001082F00AtanP5 = N3.frac (71966019579626307226907931734081730012483395715683005235999631932449015836810206363803604765634765625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F00AtanP5_exact : (q11EdgeS004G001082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G001082F00AtanP5 = N3.frac (71966019579626307226907931734081730012483395715683005235999631932449015836810206363803604765634765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bd037f018d583d95
  have hBridge2 : q11EdgeS004G001082F00AtanP4 = N3.frac (484955608293395901354886052011696980113310463920654154097452293952353352500390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4810cae5a9b5e080
  have hBridge3 : q11EdgeS004G001082F00AtanDown = N3.frac (-12181835995) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12181835995 : Int) * (-12181835995 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (148397128209077640025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F00AtanDown ^ 2) = (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) := pow_two q11EdgeS004G001082F00AtanDown
  have hBridge10 : (q11EdgeS004G001082F00AtanDown ^ 2) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (484955608293395901354886052011696980113310463920654154097452293952353352500390625 : Int) * (148397128209077640025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (71966019579626307226907931734081730012483395715683005235999631932449015836810206363803604765634765625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F00AtanP4 * (q11EdgeS004G001082F00AtanDown ^ 2)) = N3.frac (71966019579626307226907931734081730012483395715683005235999631932449015836810206363803604765634765625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71966019579626307226907931734081730012483395715683005235999631932449015836810206363803604765634765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (71966019579626307226907931734081730012483395715683005235999631932449015836810206363803604765634765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F00AtanP4 * (q11EdgeS004G001082F00AtanDown ^ 2)) = q11EdgeS004G001082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F00AtanDown ^ 2) 4 q11EdgeS004G001082F00AtanP4 q11EdgeS004G001082F00AtanP5 q11EdgeS004G001082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e98cb7b96c0c07c1 : q11EdgeS004G001082F00AtanP6 = N3.frac (10679550634254796841419992276165300996039554043374104701164506203575045172814221755269906573644606582689885017968994140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F00AtanP6_exact : (q11EdgeS004G001082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G001082F00AtanP6 = N3.frac (10679550634254796841419992276165300996039554043374104701164506203575045172814221755269906573644606582689885017968994140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e98cb7b96c0c07c1
  have hBridge2 : q11EdgeS004G001082F00AtanP5 = N3.frac (71966019579626307226907931734081730012483395715683005235999631932449015836810206363803604765634765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bd037f018d583d95
  have hBridge3 : q11EdgeS004G001082F00AtanDown = N3.frac (-12181835995) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12181835995 : Int) * (-12181835995 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (148397128209077640025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F00AtanDown ^ 2) = (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanDown) := pow_two q11EdgeS004G001082F00AtanDown
  have hBridge10 : (q11EdgeS004G001082F00AtanDown ^ 2) = N3.frac (148397128209077640025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71966019579626307226907931734081730012483395715683005235999631932449015836810206363803604765634765625 : Int) * (148397128209077640025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (10679550634254796841419992276165300996039554043374104701164506203575045172814221755269906573644606582689885017968994140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F00AtanP5 * (q11EdgeS004G001082F00AtanDown ^ 2)) = N3.frac (10679550634254796841419992276165300996039554043374104701164506203575045172814221755269906573644606582689885017968994140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10679550634254796841419992276165300996039554043374104701164506203575045172814221755269906573644606582689885017968994140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (10679550634254796841419992276165300996039554043374104701164506203575045172814221755269906573644606582689885017968994140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F00AtanP5 * (q11EdgeS004G001082F00AtanDown ^ 2)) = q11EdgeS004G001082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F00AtanDown ^ 2) 5 q11EdgeS004G001082F00AtanP5 q11EdgeS004G001082F00AtanP6 q11EdgeS004G001082F00AtanP5_exact hBridge19
def q11EdgeS004G001082F00AtanSeries : QI := ⟨((-2915313331793084814972388881208181394411009218563807908590610420682958530303701866487842909858063224311427207694847475936697201571256118793550752302465 : Rat) / (1287 * 2 ^ 494)), ((-2915313331733216537170494536142962186486861034240503216767847012607845685467779952356484521661553678646948220182763200845166392634655646717081094535807 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS004G001082F00AtanShifted : QI := ⟨((6299311050540313074895122732692615207080935081143109996173061688033658713225273941175731668013759322143664372163132780148941023626285278294124144161109690940812807563 : Rat) / (613689422607421875 * 2 ^ 494)), ((6299311050568860494411469675392306103953808939329159312210228512548241994188195579112311739139104576287708536123502239736011027500041581453061414470254105914960392821 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G001082F00AtanPositive : QI := ⟨((43005167838412177262757386647086512910666616110273669730905196441220303297458484342992860000277118659112263208715819250982262611028825048928930985176758128124612169099 : Rat) / (613689422607421875 * 2 ^ 494)), ((43005167838440724682430674620421230448234338235441898931141521305172770089013426879641856220928285723924074324029419732713187976635130192856088628325716762754587701877 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G001082F00AtanValue : QI := ⟨((1506447418545 : Rat) / 1099511627776), ((1506447418547 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f5bb56cd61504092 : q11EdgeS004G001082F00AtanSeries.lo = N3.frac (-2915313331793084814972388881208181394411009218563807908590610420682958530303701866487842909858063224311427207694847475936697201571256118793550752302465) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d6347d9df2b5e28 : q11EdgeS004G001082F00AtanSeries.hi = N3.frac (-2915313331733216537170494536142962186486861034240503216767847012607845685467779952356484521661553678646948220182763200845166392634655646717081094535807) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F00AtanSeries_exact : atser q11EdgeS004G001082F00AtanRatio = q11EdgeS004G001082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082F00AtanRatio q11EdgeS004G001082F00AtanDown q11EdgeS004G001082F00AtanUp q11EdgeS004G001082F00AtanH0 q11EdgeS004G001082F00AtanP6 q11EdgeS004G001082F00AtanSeries
    q11EdgeS004G001082F00AtanDown_exact q11EdgeS004G001082F00AtanUp_exact q11EdgeS004G001082F00AtanH0_exact q11EdgeS004G001082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F00AtanDown = N3.frac (-12181835995) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G001082F00AtanUp = N3.frac (-48727343979) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G001082F00AtanH0 = N3.frac (243640491889617285242643068203743225794661469250756299254089331207014623195191190933161628277117822732496609956217599) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bcd25d6826f40b67
  have hBridge7 : q11EdgeS004G001082F00AtanP6 = N3.frac (10679550634254796841419992276165300996039554043374104701164506203575045172814221755269906573644606582689885017968994140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e98cb7b96c0c07c1
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-12181835995 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12181835994 rfl
  have hBridge11 : q11EdgeS004G001082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-12181835995 : Int) * (243640491889617285242643068203743225794661469250756299254089331207014623195191190933161628277117822732496609956217599 : Int) * (((99 * 2 ^ 418 : Nat) : Int) : Int) = (-2967988513940445412143011637181599221722819564958448767226457065843087533330541960616505962499003727818756459380126921550676005 : Int) * 274877906944 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanH0) = N3.frac (-2967988513940445412143011637181599221722819564958448767226457065843087533330541960616505962499003727818756459380126921550676005) (((99 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G001082F00AtanDown) = N3.frac (12181835995) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12181835995) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12181835995 : Int) * (10679550634254796841419992276165300996039554043374104701164506203575045172814221755269906573644606582689885017968994140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (130096534326790164164222368822412444243563991889322459899544500087111282969939282026259028839110986806625585234305914616209716796875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G001082F00AtanDown) * q11EdgeS004G001082F00AtanP6) = N3.frac (130096534326790164164222368822412444243563991889322459899544500087111282969939282026259028839110986806625585234305914616209716796875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (130096534326790164164222368822412444243563991889322459899544500087111282969939282026259028839110986806625585234305914616209716796875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (130096534326790164164222368822412444243563991889322459899544500087111282969939282026259028839110986806625585234305914616209716796875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G001082F00AtanDown) * q11EdgeS004G001082F00AtanP6) / (13 : Rat)) = N3.frac (130096534326790164164222368822412444243563991889322459899544500087111282969939282026259028839110986806625585234305914616209716796875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-2967988513940445412143011637181599221722819564958448767226457065843087533330541960616505962499003727818756459380126921550676005 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (130096534326790164164222368822412444243563991889322459899544500087111282969939282026259028839110986806625585234305914616209716796875 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-2915313331793084814972388881208181394411009218563807908590610420682958530303701866487842909858063224311427207694847475936697201571256118793550752302465 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanH0) - (((-q11EdgeS004G001082F00AtanDown) * q11EdgeS004G001082F00AtanP6) / (13 : Rat))) = N3.frac (-2915313331793084814972388881208181394411009218563807908590610420682958530303701866487842909858063224311427207694847475936697201571256118793550752302465) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-2967988513940445412143011637181599221722819564958448767226457065843087533330541960616505962499003727818756459380126921550676005 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (130096534326790164164222368822412444243563991889322459899544500087111282969939282026259028839110986806625585234305914616209716796875 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-2915313331793084789213275084503728889894980191726143948364940026597111470193890849239808881810085383112139497550872088224831325178685024784026826521215 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanH0) + (((-q11EdgeS004G001082F00AtanDown) * q11EdgeS004G001082F00AtanP6) / (13 : Rat))) = N3.frac (-2915313331793084789213275084503728889894980191726143948364940026597111470193890849239808881810085383112139497550872088224831325178685024784026826521215) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-48727343979 : Int) * 274877906944 - (-12181835995 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G001082F00AtanUp - q11EdgeS004G001082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-2915313331793084789213275084503728889894980191726143948364940026597111470193890849239808881810085383112139497550872088224831325178685024784026826521215 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 494 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-2915313331733216537170494536142962186486861034240503216767847012607845685467779952356484521661553678646948220182763200845166392634655646717081094535807 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanH0) + (((-q11EdgeS004G001082F00AtanDown) * q11EdgeS004G001082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G001082F00AtanUp - q11EdgeS004G001082F00AtanDown)) = N3.frac (-2915313331733216537170494536142962186486861034240503216767847012607845685467779952356484521661553678646948220182763200845166392634655646717081094535807) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G001082F00AtanSeries.lo = N3.frac (-2915313331793084814972388881208181394411009218563807908590610420682958530303701866487842909858063224311427207694847475936697201571256118793550752302465) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f5bb56cd61504092
  have hBridge53 : q11EdgeS004G001082F00AtanSeries.hi = N3.frac (-2915313331733216537170494536142962186486861034240503216767847012607845685467779952356484521661553678646948220182763200845166392634655646717081094535807) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d6347d9df2b5e28
  have hInt54 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-2915313331793084814972388881208181394411009218563807908590610420682958530303701866487842909858063224311427207694847475936697201571256118793550752302465 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (-2915313331793084814972388881208181394411009218563807908590610420682958530303701866487842909858063224311427207694847475936697201571256118793550752302465 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanH0) - (((-q11EdgeS004G001082F00AtanDown) * q11EdgeS004G001082F00AtanP6) / (13 : Rat))) = q11EdgeS004G001082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-2915313331733216537170494536142962186486861034240503216767847012607845685467779952356484521661553678646948220182763200845166392634655646717081094535807 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (-2915313331733216537170494536142962186486861034240503216767847012607845685467779952356484521661553678646948220182763200845166392634655646717081094535807 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G001082F00AtanDown * q11EdgeS004G001082F00AtanH0) + (((-q11EdgeS004G001082F00AtanDown) * q11EdgeS004G001082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G001082F00AtanUp - q11EdgeS004G001082F00AtanDown)) = q11EdgeS004G001082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b393a32b303da2ad : q11EdgeS004G001082F00AtanShifted.lo = N3.frac (6299311050540313074895122732692615207080935081143109996173061688033658713225273941175731668013759322143664372163132780148941023626285278294124144161109690940812807563) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2dfa1185e324ef1 : q11EdgeS004G001082F00AtanShifted.hi = N3.frac (6299311050568860494411469675392306103953808939329159312210228512548241994188195579112311739139104576287708536123502239736011027500041581453061414470254105914960392821) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F00AtanShifted_exact : atanS q11EdgeS004G001082F00AtanReduced = q11EdgeS004G001082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082F00AtanReduced q11EdgeS004G001082F00AtanRatio q11EdgeS004G001082F00AtanIndex q11EdgeS004G001082F00AtanSeries q11EdgeS004G001082F00AtanShifted
    q11EdgeS004G001082F00AtanIndex_exact q11EdgeS004G001082F00AtanRatio_exact q11EdgeS004G001082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G001082F00AtanSeries.lo = N3.frac (-2915313331793084814972388881208181394411009218563807908590610420682958530303701866487842909858063224311427207694847475936697201571256118793550752302465) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f5bb56cd61504092
  have hBridge9 : q11EdgeS004G001082F00AtanSeries.hi = N3.frac (-2915313331733216537170494536142962186486861034240503216767847012607845685467779952356484521661553678646948220182763200845166392634655646717081094535807) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d6347d9df2b5e28
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (-2915313331793084814972388881208181394411009218563807908590610420682958530303701866487842909858063224311427207694847475936697201571256118793550752302465 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (6299311050540313074895122732692615207080935081143109996173061688033658713225273941175731668013759322143664372163132780148941023626285278294124144161109690940812807563 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G001082F00AtanSeries.lo) = N3.frac (6299311050540313074895122732692615207080935081143109996173061688033658713225273941175731668013759322143664372163132780148941023626285278294124144161109690940812807563) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (-2915313331733216537170494536142962186486861034240503216767847012607845685467779952356484521661553678646948220182763200845166392634655646717081094535807 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (6299311050568860494411469675392306103953808939329159312210228512548241994188195579112311739139104576287708536123502239736011027500041581453061414470254105914960392821 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G001082F00AtanSeries.hi) = N3.frac (6299311050568860494411469675392306103953808939329159312210228512548241994188195579112311739139104576287708536123502239736011027500041581453061414470254105914960392821) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G001082F00AtanShifted.lo = N3.frac (6299311050540313074895122732692615207080935081143109996173061688033658713225273941175731668013759322143664372163132780148941023626285278294124144161109690940812807563) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b393a32b303da2ad
  have hBridge21 : q11EdgeS004G001082F00AtanShifted.hi = N3.frac (6299311050568860494411469675392306103953808939329159312210228512548241994188195579112311739139104576287708536123502239736011027500041581453061414470254105914960392821) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b2dfa1185e324ef1
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (6299311050540313074895122732692615207080935081143109996173061688033658713225273941175731668013759322143664372163132780148941023626285278294124144161109690940812807563 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (6299311050540313074895122732692615207080935081143109996173061688033658713225273941175731668013759322143664372163132780148941023626285278294124144161109690940812807563 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G001082F00AtanSeries.lo) = q11EdgeS004G001082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (6299311050568860494411469675392306103953808939329159312210228512548241994188195579112311739139104576287708536123502239736011027500041581453061414470254105914960392821 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (6299311050568860494411469675392306103953808939329159312210228512548241994188195579112311739139104576287708536123502239736011027500041581453061414470254105914960392821 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G001082F00AtanSeries.hi) = q11EdgeS004G001082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G001082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_13190ce8134bfd99 : q11EdgeS004G001082F00AtanPositive.lo = N3.frac (43005167838412177262757386647086512910666616110273669730905196441220303297458484342992860000277118659112263208715819250982262611028825048928930985176758128124612169099) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55b390bb5785459a : q11EdgeS004G001082F00AtanPositive.hi = N3.frac (43005167838440724682430674620421230448234338235441898931141521305172770089013426879641856220928285723924074324029419732713187976635130192856088628325716762754587701877) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G001082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F00AtanPositive_exact : atanP q11EdgeS004G001082F00AtanMagnitude = q11EdgeS004G001082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082F00AtanMagnitude q11EdgeS004G001082F00AtanReduced q11EdgeS004G001082F00AtanShifted q11EdgeS004G001082F00AtanPositive
    q11EdgeS004G001082F00AtanReduced_exact q11EdgeS004G001082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F00AtanMagnitude = N3.frac (4883499132967402521743) (993444788650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt7 : (1 : Int) * 993444788650000000000 < (4883499132967402521743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3890054344317402521742 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G001082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G001082F00AtanShifted.lo = N3.frac (6299311050540313074895122732692615207080935081143109996173061688033658713225273941175731668013759322143664372163132780148941023626285278294124144161109690940812807563) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b393a32b303da2ad
  have hBridge24 : q11EdgeS004G001082F00AtanShifted.hi = N3.frac (6299311050568860494411469675392306103953808939329159312210228512548241994188195579112311739139104576287708536123502239736011027500041581453061414470254105914960392821) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b2dfa1185e324ef1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (6299311050568860494411469675392306103953808939329159312210228512548241994188195579112311739139104576287708536123502239736011027500041581453061414470254105914960392821 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (43005167838412177262757386647086512910666616110273669730905196441220303297458484342992860000277118659112263208715819250982262611028825048928930985176758128124612169099 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082F00AtanShifted.hi) = N3.frac (43005167838412177262757386647086512910666616110273669730905196441220303297458484342992860000277118659112263208715819250982262611028825048928930985176758128124612169099) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (6299311050540313074895122732692615207080935081143109996173061688033658713225273941175731668013759322143664372163132780148941023626285278294124144161109690940812807563 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (43005167838440724682430674620421230448234338235441898931141521305172770089013426879641856220928285723924074324029419732713187976635130192856088628325716762754587701877 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082F00AtanShifted.lo) = N3.frac (43005167838440724682430674620421230448234338235441898931141521305172770089013426879641856220928285723924074324029419732713187976635130192856088628325716762754587701877) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G001082F00AtanPositive.lo = N3.frac (43005167838412177262757386647086512910666616110273669730905196441220303297458484342992860000277118659112263208715819250982262611028825048928930985176758128124612169099) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_13190ce8134bfd99
  have hBridge46 : q11EdgeS004G001082F00AtanPositive.hi = N3.frac (43005167838440724682430674620421230448234338235441898931141521305172770089013426879641856220928285723924074324029419732713187976635130192856088628325716762754587701877) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55b390bb5785459a
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (43005167838412177262757386647086512910666616110273669730905196441220303297458484342992860000277118659112263208715819250982262611028825048928930985176758128124612169099 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (43005167838412177262757386647086512910666616110273669730905196441220303297458484342992860000277118659112263208715819250982262611028825048928930985176758128124612169099 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082F00AtanShifted.hi) = q11EdgeS004G001082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (43005167838440724682430674620421230448234338235441898931141521305172770089013426879641856220928285723924074324029419732713187976635130192856088628325716762754587701877 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (43005167838440724682430674620421230448234338235441898931141521305172770089013426879641856220928285723924074324029419732713187976635130192856088628325716762754587701877 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082F00AtanShifted.lo) = q11EdgeS004G001082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G001082F00AtanValue_exact : atanI q11EdgeS004G001082F00AtanArgument = q11EdgeS004G001082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082F00AtanArgument q11EdgeS004G001082F00AtanMagnitude q11EdgeS004G001082F00AtanPositive q11EdgeS004G001082F00AtanValue
    q11EdgeS004G001082F00AtanMagnitude_exact q11EdgeS004G001082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F00AtanArgument = N3.frac (4883499132967402521743) (993444788650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt7 : (0 : Int) * 993444788650000000000 ≤ (4883499132967402521743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883499132967402521743 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082F00AtanPositive.lo = N3.frac (43005167838412177262757386647086512910666616110273669730905196441220303297458484342992860000277118659112263208715819250982262611028825048928930985176758128124612169099) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_13190ce8134bfd99
  have hBridge10 : q11EdgeS004G001082F00AtanPositive.hi = N3.frac (43005167838440724682430674620421230448234338235441898931141521305172770089013426879641856220928285723924074324029419732713187976635130192856088628325716762754587701877) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55b390bb5785459a
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1506447418545 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (43005167838412177262757386647086512910666616110273669730905196441220303297458484342992860000277118659112263208715819250982262611028825048928930985176758128124612169099 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7127374983146879351529844572958117932124640706182925021133423820399943722836097302480997243098712567411279565337582712694960023449771617313704856931092214739657293824 rfl
  have hInt13 : (43005167838412177262757386647086512910666616110273669730905196441220303297458484342992860000277118659112263208715819250982262611028825048928930985176758128124612169099 : Int) * 1099511627776 < ((1506447418545 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24260831143858448787439808823477858907706967181393777097270755922083286182328264831072393027547491861359792781172185440949114544513072313851884647068907785260342706175 rfl
  have hBridge14 : (rdn q11EdgeS004G001082F00AtanPositive.lo) = N3.frac (1506447418545) 1099511627776 := root129_rdn_cert (1506447418545 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1506447418547 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (43005167838440724682430674620421230448234338235441898931141521305172770089013426879641856220928285723924074324029419732713187976635130192856088628325716762754587701877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7127388729923016879819553800782726772462738609902417951047751151075672426752106093564373077807038647747113598135313335607379423797989077819358154225933702531280535551 rfl
  have hInt17 : (43005167838440724682430674620421230448234338235441898931141521305172770089013426879641856220928285723924074324029419732713187976635130192856088628325716762754587701877 : Int) * 1099511627776 ≤ (1506447418547 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24260817397082311259150099595653250067368869277674284167356428591407557478412256039989017192839165781023958748374454818036695144164854853346231349774066297468719464448 rfl
  have hBridge18 : (rup q11EdgeS004G001082F00AtanPositive.hi) = N3.frac (1506447418547) 1099511627776 := root129_rup_cert (1506447418547 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082F00AtanValue.lo = N3.frac (1506447418545) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G001082F00AtanValue.hi = N3.frac (1506447418547) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1506447418545 : Int) * 1099511627776 = (1506447418545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082F00AtanPositive.lo) = q11EdgeS004G001082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1506447418547 : Int) * 1099511627776 = (1506447418547 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082F00AtanPositive.hi) = q11EdgeS004G001082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082F00 : EV := ⟨⟨((930748961075 : Rat) / 1099511627776), ((116343620135 : Rat) / 137438953472)⟩, ⟨((2264458037609 : Rat) / 2199023255552), ((2264458037611 : Rat) / 2199023255552)⟩, ⟨((1506447418545 : Rat) / 1099511627776), ((1506447418547 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G001082F00AtU_exact : edge q11EdgeS004G001082F00U q11EdgeS004G001082Y = q11EdgeS004G001082F00 := by
  refine q11Edge082_exact q11EdgeS004G001082F00U q11EdgeS004G001082Y q11EdgeS004G001082F00LogArgument q11EdgeS004G001082F00AtanArgument q11EdgeS004G001082F00LogValue q11EdgeS004G001082F00AtanValue q11EdgeS004G001082F00
    q11EdgeS004G001082F00LogArgument_exact q11EdgeS004G001082F00AtanArgument_exact q11EdgeS004G001082F00LogValue_exact q11EdgeS004G001082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F00U = N3.frac (14650497398902207565229) (5338757572619232605000) := rfl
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
  have hInt18 : (0 : Int) * 5338757572619232605000 ≤ (14650497398902207565229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14650497398902207565229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082F00LogValue.lo = N3.frac (2264458037609) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G001082F00LogValue.hi = N3.frac (2264458037611) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2264458037609 : Int) * (2199023255552 : Int) = (2264458037609 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F00LogValue.lo) = N3.frac (2264458037609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2264458037611 : Int) * (2199023255552 : Int) = (2264458037611 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F00LogValue.hi) = N3.frac (2264458037611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082F00AtanValue.lo = N3.frac (1506447418545) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G001082F00AtanValue.hi = N3.frac (1506447418547) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2264458037609 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (65434782057 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F00LogValue.lo) - (1 : Rat)) = N3.frac (65434782057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14650497398902207565229 : Int) * (65434782057 : Int) * (11740052057944037938735045672960000 : Int) = (958652104323811343086936226296053 : Int) * 5338757572619232605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F00LogValue.lo) - (1 : Rat))) = N3.frac (958652104323811343086936226296053) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (1506447418545 : Int) * (9171915670268779639636754432 : Int) = (7015182831228635697723046875 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082F00AtanValue.lo) = N3.frac (7015182831228635697723046875) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((958652104323811343086936226296053 : Int) * 9171915670268779639636754432 + (7015182831228635697723046875 : Int) * 11740052057944037938735045672960000) * (11740052057944037938735045672960000 : Int) = (9938086128296465036172436226296053 : Int) * 11740052057944037938735045672960000 * 9171915670268779639636754432 := rfl
  have hBridge57 : ((q11EdgeS004G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F00AtanValue.lo)) = N3.frac (9938086128296465036172436226296053) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2264458037611 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (65434782059 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F00LogValue.hi) - (1 : Rat)) = N3.frac (65434782059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14650497398902207565229 : Int) * (65434782059 : Int) * (11740052057944037938735045672960000 : Int) = (958652104353112337884740641426511 : Int) * 5338757572619232605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F00LogValue.hi) - (1 : Rat))) = N3.frac (958652104353112337884740641426511) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (1506447418547 : Int) * (9171915670268779639636754432 : Int) = (7015182831237949242616640625 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082F00AtanValue.hi) = N3.frac (7015182831237949242616640625) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((958652104353112337884740641426511 : Int) * 9171915670268779639636754432 + (7015182831237949242616640625 : Int) * 11740052057944037938735045672960000) * (11740052057944037938735045672960000 : Int) = (9938086128337687368434040641426511 : Int) * 11740052057944037938735045672960000 * 9171915670268779639636754432 := rfl
  have hBridge77 : ((q11EdgeS004G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F00AtanValue.hi)) = N3.frac (9938086128337687368434040641426511) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11740052057944037938735045672960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (930748961075 : Int) * 11740052057944037938735045672960000 ≤ (9938086128296465036172436226296053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3502833860597815998129709281968128 rfl
  have hInt80 : (9938086128296465036172436226296053 : Int) * 1099511627776 < ((930748961075 : Int)+1) * 11740052057944037938735045672960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8237218197346221940605336390991871 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F00AtanValue.lo))) = N3.frac (930748961075) 1099511627776 := root129_rdn_cert (930748961075 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11740052057944037938735045672960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((930748961080 : Int)-1) * 11740052057944037938735045672960000 < (9938086128337687368434040641426511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1867059274501454188667845566529535 rfl
  have hInt84 : (9938086128337687368434040641426511 : Int) * 1099511627776 ≤ (930748961080 : Int) * 11740052057944037938735045672960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9872992783442583750067200106430464 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F00AtanValue.hi))) = N3.frac (930748961080) 1099511627776 := root129_rup_cert (930748961080 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082F00.g.lo = N3.frac (930748961075) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (930748961075 : Int) * 1099511627776 = (930748961075 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F00AtanValue.lo))) = q11EdgeS004G001082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082F00.g.hi = N3.frac (116343620135) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (930748961080 : Int) * 137438953472 = (116343620135 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F00AtanValue.hi))) = q11EdgeS004G001082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082F00.l.lo = N3.frac (2264458037609) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2264458037609 : Int) * 2199023255552 = (2264458037609 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F00LogValue.lo) = q11EdgeS004G001082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082F00.l.hi = N3.frac (2264458037611) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2264458037611 : Int) * 2199023255552 = (2264458037611 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F00LogValue.hi) = q11EdgeS004G001082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082F00.a.lo = N3.frac (1506447418545) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1506447418545 : Int) * 1099511627776 = (1506447418545 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G001082F00AtanValue.lo = q11EdgeS004G001082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082F00.a.hi = N3.frac (1506447418547) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1506447418547 : Int) * 1099511627776 = (1506447418547 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G001082F00AtanValue.hi = q11EdgeS004G001082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082F00_exact : edge (q11EdgeS004G001082X + frequencyEdge 0) q11EdgeS004G001082Y = q11EdgeS004G001082F00 := by
  rw [q11EdgeS004G001082F00U_exact]
  exact q11EdgeS004G001082F00AtU_exact

end Li2Lean.P0.Q11Data
end
