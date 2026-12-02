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
def q11EdgeS004G001082E0U : Rat := ((11981118612592591262729 : Rat) / 5338757572619232605000)
def q11EdgeS004G001082E0LogArgument : Rat := ((152429596141875207478135672028958750704527441 : Rat) / 28502332419199200701929519139095086025000000)
def q11EdgeS004G001082E0AtanArgument : Rat := ((11981118612592591262729 : Rat) / 2980334365950000000000)
theorem q11EdgeS004G001082E0U_exact : q11EdgeS004G001082X = q11EdgeS004G001082E0U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : q11EdgeS004G001082E0U = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11981118612592591262729 : Int) * 5338757572619232605000 = (11981118612592591262729 : Int) * 5338757572619232605000 := rfl
  have hBridge6 : q11EdgeS004G001082X = q11EdgeS004G001082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G001082E0LogArgument_exact : q11EdgeS004G001082E0U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082E0LogArgument := by
  have hBridge1 : q11EdgeS004G001082E0U = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hInt2 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11981118612592591262729 : Int) * (11981118612592591262729 : Int) * (28502332419199200701929519139095086025000000 : Int) = (143547203209012618958733172028958750704527441 : Int) * 5338757572619232605000 * 5338757572619232605000 := rfl
  have hBridge6 : (q11EdgeS004G001082E0U * q11EdgeS004G001082E0U) = N3.frac (143547203209012618958733172028958750704527441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E0U ^ 2) = (q11EdgeS004G001082E0U * q11EdgeS004G001082E0U) := pow_two q11EdgeS004G001082E0U
  have hBridge8 : (q11EdgeS004G001082E0U ^ 2) = N3.frac (143547203209012618958733172028958750704527441) (28502332419199200701929519139095086025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((143547203209012618958733172028958750704527441 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 28502332419199200701929519139095086025000000) * (28502332419199200701929519139095086025000000 : Int) = (152429596141875207478135672028958750704527441 : Int) * 28502332419199200701929519139095086025000000 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082E0U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (152429596141875207478135672028958750704527441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082E0LogArgument = N3.frac (152429596141875207478135672028958750704527441) (28502332419199200701929519139095086025000000) := rfl
  have hInt23 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152429596141875207478135672028958750704527441 : Int) * 28502332419199200701929519139095086025000000 = (152429596141875207478135672028958750704527441 : Int) * 28502332419199200701929519139095086025000000 := rfl
  have hBridge26 : ((q11EdgeS004G001082E0U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082E0AtanArgument_exact : q11EdgeS004G001082E0U / q11EdgeS004G001082Y = q11EdgeS004G001082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G001082E0U = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11981118612592591262729 : Int) * 1067751514523846521 * (2980334365950000000000 : Int) = (11981118612592591262729 : Int) * 5338757572619232605000 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082E0U / q11EdgeS004G001082Y) = N3.frac (11981118612592591262729) (2980334365950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082E0AtanArgument = N3.frac (11981118612592591262729) (2980334365950000000000) := rfl
  have hInt10 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11981118612592591262729 : Int) * 2980334365950000000000 = (11981118612592591262729 : Int) * 2980334365950000000000 := rfl
  have hBridge13 : (q11EdgeS004G001082E0U / q11EdgeS004G001082Y) = q11EdgeS004G001082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082E0LogK : Int := 3
def q11EdgeS004G001082E0LogDown : Rat := ((735019291185 : Rat) / 1099511627776)
def q11EdgeS004G001082E0LogUp : Rat := ((367509645593 : Rat) / 549755813888)
def q11EdgeS004G001082E0LogY : Rat := ((-364492336591 : Rat) / 1834530918961)
theorem q11EdgeS004G001082E0LogK_exact : logRed q11EdgeS004G001082E0LogArgument = q11EdgeS004G001082E0LogK := by
  have hBridge1 : q11EdgeS004G001082E0LogArgument = N3.frac (152429596141875207478135672028958750704527441) (28502332419199200701929519139095086025000000) := rfl
  have hInt2 : (28502332419199200701929519139095086025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13178123969698143614094796540650899766797839 : Int) * 152429596141875207478135672028958750704527441 + (70476201212766945824633130065793652144720091 : Int) * 28502332419199200701929519139095086025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082E0LogArgument.num = (152429596141875207478135672028958750704527441 : Int) ∧ q11EdgeS004G001082E0LogArgument.den = (28502332419199200701929519139095086025000000 : Nat) := N3.canonical hInt2 (-13178123969698143614094796540650899766797839) (70476201212766945824633130065793652144720091) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 152429596141875207478135672028958750704527441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (152429596141875207478135672028958750704527441 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 152429596141875207478135672028958750704527441 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (152429596141875207478135672028958750704527441 : Int) * 1 * (114009329676796802807718076556380344100000000 : Int) = (152429596141875207478135672028958750704527441 : Int) * 28502332419199200701929519139095086025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G001082E0LogArgument / pow2z (2 : Int)) = N3.frac (152429596141875207478135672028958750704527441) (114009329676796802807718076556380344100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (114009329676796802807718076556380344100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114009329676796802807718076556380344099999999 rfl
  have hInt41 : (4 : Int) * 114009329676796802807718076556380344100000000 < (152429596141875207478135672028958750704527441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251469718438411203534709861354875713582322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G001082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G001082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 152429596141875207478135672028958750704527441 : Int) - (Nat.log2 28502332419199200701929519139095086025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G001082E0LogArgument (2) he hBridge42
theorem q11EdgeS004G001082E0LogDown_exact : rdn (q11EdgeS004G001082E0LogArgument / pow2z q11EdgeS004G001082E0LogK) = q11EdgeS004G001082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G001082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G001082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E0LogArgument = N3.frac (152429596141875207478135672028958750704527441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228018659353593605615436153112760688200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152429596141875207478135672028958750704527441 : Int) * 1 * (228018659353593605615436153112760688200000000 : Int) = (152429596141875207478135672028958750704527441 : Int) * 28502332419199200701929519139095086025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082E0LogArgument / pow2z q11EdgeS004G001082E0LogK) = N3.frac (152429596141875207478135672028958750704527441) (228018659353593605615436153112760688200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (228018659353593605615436153112760688200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735019291185 : Int) * 228018659353593605615436153112760688200000000 ≤ (152429596141875207478135672028958750704527441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159156529336363726767616178197559949769801216 rfl
  have hInt18 : (152429596141875207478135672028958750704527441 : Int) * 1099511627776 < ((735019291185 : Int)+1) * 228018659353593605615436153112760688200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68862130017229878847819974915200738430198783 rfl
  have hBridge19 : (rdn (q11EdgeS004G001082E0LogArgument / pow2z q11EdgeS004G001082E0LogK)) = N3.frac (735019291185) 1099511627776 := root129_rdn_cert (735019291185 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082E0LogDown = N3.frac (735019291185) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735019291185 : Int) * 1099511627776 = (735019291185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G001082E0LogArgument / pow2z q11EdgeS004G001082E0LogK)) = q11EdgeS004G001082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082E0LogUp_exact : rup (q11EdgeS004G001082E0LogArgument / pow2z q11EdgeS004G001082E0LogK) = q11EdgeS004G001082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G001082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G001082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E0LogArgument = N3.frac (152429596141875207478135672028958750704527441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228018659353593605615436153112760688200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152429596141875207478135672028958750704527441 : Int) * 1 * (228018659353593605615436153112760688200000000 : Int) = (152429596141875207478135672028958750704527441 : Int) * 28502332419199200701929519139095086025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082E0LogArgument / pow2z q11EdgeS004G001082E0LogK) = N3.frac (152429596141875207478135672028958750704527441) (228018659353593605615436153112760688200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (228018659353593605615436153112760688200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735019291186 : Int)-1) * 228018659353593605615436153112760688200000000 < (152429596141875207478135672028958750704527441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159156529336363726767616178197559949769801215 rfl
  have hInt18 : (152429596141875207478135672028958750704527441 : Int) * 1099511627776 ≤ (735019291186 : Int) * 228018659353593605615436153112760688200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68862130017229878847819974915200738430198784 rfl
  have hBridge19 : (rup (q11EdgeS004G001082E0LogArgument / pow2z q11EdgeS004G001082E0LogK)) = N3.frac (735019291186) 1099511627776 := root129_rup_cert (735019291186 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082E0LogUp = N3.frac (367509645593) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735019291186 : Int) * 549755813888 = (367509645593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G001082E0LogArgument / pow2z q11EdgeS004G001082E0LogK)) = q11EdgeS004G001082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082E0LogY_exact : logCoordinate q11EdgeS004G001082E0LogDown = q11EdgeS004G001082E0LogY := by
  have hBridge1 : q11EdgeS004G001082E0LogDown = N3.frac (735019291185) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735019291185 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364492336591 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082E0LogDown - (1 : Rat)) = N3.frac (-364492336591) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735019291185 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834530918961 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082E0LogDown + (1 : Rat)) = N3.frac (1834530918961) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364492336591 : Int) * 1099511627776 * (1834530918961 : Int) = (-364492336591 : Int) * 1099511627776 * (1834530918961 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082E0LogDown - (1 : Rat)) / (q11EdgeS004G001082E0LogDown + (1 : Rat))) = N3.frac (-364492336591) (1834530918961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082E0LogDown = ((q11EdgeS004G001082E0LogDown - (1 : Rat)) / (q11EdgeS004G001082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082E0LogDown = N3.frac (-364492336591) (1834530918961) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082E0LogY = N3.frac (-364492336591) (1834530918961) := rfl
  have hInt23 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364492336591 : Int) * 1834530918961 = (-364492336591 : Int) * 1834530918961 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082E0LogDown = q11EdgeS004G001082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082E0LogH0 : Rat := ((1516241698651245739502031488685798927178510768846947874591140366153467381701432339994667359922090499565689130201305337350361068 : Rat) / 1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465)
def q11EdgeS004G001082E0LogH1 : Rat := ((151789219848100169987455931410776232993722675081802684003789005086515872662577418903319310036770980963 : Rat) / 444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665)
def q11EdgeS004G001082E0LogH2 : Rat := ((27185478529957028057495970762706789853059353199558143983823127017091361174368 : Rat) / 132084985589954943819161495230981695147439993007288758206382171397024786141865)
def q11EdgeS004G001082E0LogH3 : Rat := ((1156875328430324505824404152960244083427245360748079 : Rat) / 7849344267810077430508929536631811716177756706922613)
def q11EdgeS004G001082E0LogH4 : Rat := ((38216232589764904180026260 : Rat) / 333184865569765223782632579)
def q11EdgeS004G001082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082E0LogP1 : Rat := ((132854663433566837501281 : Rat) / 3365503692623891149319521)
def q11EdgeS004G001082E0LogP2 : Rat := ((17650361596046321356397101227468204487676640961 : Rat) / 11326615105065046797271182592542296848741351669441)
def q11EdgeS004G001082E0LogP3 : Rat := ((2344932849323487614145705944958511561443670026043306857032444614571041 : Rat) / 38119764961025957812167819691481008700559882541786077404439299104480457761)
def q11EdgeS004G001082E0LogP4 : Rat := ((311535264471186844596054194530116980871534150510995556791983142683983664131514227004103003521 : Rat) / 128292209738287681098011530153640518003862993106980393222149788899713875593888386741718957733252481)
def q11EdgeS004G001082E0LogP5 : Rat := ((41388912709006760835739817900937907293225279183841727754894069304617927030754099873276594712248776908643590785010401 : Rat) / 431767905609085918675837764391217903897714045000319705521962275587381992324344516529718562903335393969041960972077234981601)
def q11EdgeS004G001082E0LogP6 : Rat := ((5498710067836370266414450121761280538132806104773178716249658764023557068592464645841540583025473162456618076202481030870937405972435823681 : Rat) / 1453116480683862342918478818862179711129108390696992839994505481392041405260846441211823213831151998639568153167595731116194397032065131948105133121)
theorem q11EdgeS004G001082E0LogH6_exact : hsum (q11EdgeS004G001082E0LogY ^ 2) 6 0 = q11EdgeS004G001082E0LogH6 := by
  have hBridge1 : q11EdgeS004G001082E0LogY = N3.frac (-364492336591) (1834530918961) := rfl
  have hInt2 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364492336591 : Int) * (-364492336591 : Int) * (3365503692623891149319521 : Int) = (132854663433566837501281 : Int) * 1834530918961 * 1834530918961 := rfl
  have hBridge6 : (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) = N3.frac (132854663433566837501281) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E0LogY ^ 2) = (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) := pow_two q11EdgeS004G001082E0LogY
  have hBridge8 : (q11EdgeS004G001082E0LogY ^ 2) = N3.frac (132854663433566837501281) (3365503692623891149319521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082E0LogH5_exact : hsum (q11EdgeS004G001082E0LogY ^ 2) 5 1 = q11EdgeS004G001082E0LogH5 := by
  have hBridge1 : q11EdgeS004G001082E0LogY = N3.frac (-364492336591) (1834530918961) := rfl
  have hInt2 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364492336591 : Int) * (-364492336591 : Int) * (3365503692623891149319521 : Int) = (132854663433566837501281 : Int) * 1834530918961 * 1834530918961 := rfl
  have hBridge6 : (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) = N3.frac (132854663433566837501281) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E0LogY ^ 2) = (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) := pow_two q11EdgeS004G001082E0LogY
  have hBridge8 : (q11EdgeS004G001082E0LogY ^ 2) = N3.frac (132854663433566837501281) (3365503692623891149319521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132854663433566837501281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3365503692623891149319521 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH6)) = q11EdgeS004G001082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082E0LogY ^ 2) 5 0 q11EdgeS004G001082E0LogH6 q11EdgeS004G001082E0LogH5 q11EdgeS004G001082E0LogH6_exact hBridge32
theorem q11EdgeS004G001082E0LogH4_exact : hsum (q11EdgeS004G001082E0LogY ^ 2) 4 2 = q11EdgeS004G001082E0LogH4 := by
  have hBridge1 : q11EdgeS004G001082E0LogY = N3.frac (-364492336591) (1834530918961) := rfl
  have hInt2 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364492336591 : Int) * (-364492336591 : Int) * (3365503692623891149319521 : Int) = (132854663433566837501281 : Int) * 1834530918961 * 1834530918961 := rfl
  have hBridge6 : (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) = N3.frac (132854663433566837501281) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E0LogY ^ 2) = (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) := pow_two q11EdgeS004G001082E0LogY
  have hBridge8 : (q11EdgeS004G001082E0LogY ^ 2) = N3.frac (132854663433566837501281) (3365503692623891149319521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E0LogH4 = N3.frac (38216232589764904180026260) (333184865569765223782632579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37020540618862802642514731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132854663433566837501281 : Int) * (1 : Int) * (37020540618862802642514731 : Int) = (132854663433566837501281 : Int) * 3365503692623891149319521 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH5) = N3.frac (132854663433566837501281) (37020540618862802642514731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37020540618862802642514731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333184865569765223782632579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37020540618862802642514731 + (132854663433566837501281 : Int) * 9) * (333184865569765223782632579 : Int) = (38216232589764904180026260 : Int) * 9 * 37020540618862802642514731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH5)) = N3.frac (38216232589764904180026260) (333184865569765223782632579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333184865569765223782632579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333184865569765223782632579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38216232589764904180026260 : Int) * 333184865569765223782632579 = (38216232589764904180026260 : Int) * 333184865569765223782632579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH5)) = q11EdgeS004G001082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082E0LogY ^ 2) 4 1 q11EdgeS004G001082E0LogH5 q11EdgeS004G001082E0LogH4 q11EdgeS004G001082E0LogH5_exact hBridge32
theorem q11EdgeS004G001082E0LogH3_exact : hsum (q11EdgeS004G001082E0LogY ^ 2) 3 3 = q11EdgeS004G001082E0LogH3 := by
  have hBridge1 : q11EdgeS004G001082E0LogY = N3.frac (-364492336591) (1834530918961) := rfl
  have hInt2 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364492336591 : Int) * (-364492336591 : Int) * (3365503692623891149319521 : Int) = (132854663433566837501281 : Int) * 1834530918961 * 1834530918961 := rfl
  have hBridge6 : (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) = N3.frac (132854663433566837501281) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E0LogY ^ 2) = (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) := pow_two q11EdgeS004G001082E0LogY
  have hBridge8 : (q11EdgeS004G001082E0LogY ^ 2) = N3.frac (132854663433566837501281) (3365503692623891149319521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E0LogH3 = N3.frac (1156875328430324505824404152960244083427245360748079) (7849344267810077430508929536631811716177756706922613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082E0LogH4 = N3.frac (38216232589764904180026260) (333184865569765223782632579) := rfl
  have hInt19 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333184865569765223782632579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1121334895401439632929847076661687388025393815274659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132854663433566837501281 : Int) * (38216232589764904180026260 : Int) * (1121334895401439632929847076661687388025393815274659 : Int) = (5077204718412124699222439471222385057407363639060 : Int) * 3365503692623891149319521 * 333184865569765223782632579 := rfl
  have hBridge23 : ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH4) = N3.frac (5077204718412124699222439471222385057407363639060) (1121334895401439632929847076661687388025393815274659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1121334895401439632929847076661687388025393815274659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7849344267810077430508929536631811716177756706922613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1121334895401439632929847076661687388025393815274659 + (5077204718412124699222439471222385057407363639060 : Int) * 7) * (7849344267810077430508929536631811716177756706922613 : Int) = (1156875328430324505824404152960244083427245360748079 : Int) * 7 * 1121334895401439632929847076661687388025393815274659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH4)) = N3.frac (1156875328430324505824404152960244083427245360748079) (7849344267810077430508929536631811716177756706922613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7849344267810077430508929536631811716177756706922613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7849344267810077430508929536631811716177756706922613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1156875328430324505824404152960244083427245360748079 : Int) * 7849344267810077430508929536631811716177756706922613 = (1156875328430324505824404152960244083427245360748079 : Int) * 7849344267810077430508929536631811716177756706922613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH4)) = q11EdgeS004G001082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082E0LogY ^ 2) 3 2 q11EdgeS004G001082E0LogH4 q11EdgeS004G001082E0LogH3 q11EdgeS004G001082E0LogH4_exact hBridge32
theorem q11EdgeS004G001082E0LogH2_exact : hsum (q11EdgeS004G001082E0LogY ^ 2) 2 4 = q11EdgeS004G001082E0LogH2 := by
  have hBridge1 : q11EdgeS004G001082E0LogY = N3.frac (-364492336591) (1834530918961) := rfl
  have hInt2 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364492336591 : Int) * (-364492336591 : Int) * (3365503692623891149319521 : Int) = (132854663433566837501281 : Int) * 1834530918961 * 1834530918961 := rfl
  have hBridge6 : (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) = N3.frac (132854663433566837501281) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E0LogY ^ 2) = (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) := pow_two q11EdgeS004G001082E0LogY
  have hBridge8 : (q11EdgeS004G001082E0LogY ^ 2) = N3.frac (132854663433566837501281) (3365503692623891149319521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E0LogH2 = N3.frac (27185478529957028057495970762706789853059353199558143983823127017091361174368) (132084985589954943819161495230981695147439993007288758206382171397024786141865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082E0LogH3 = N3.frac (1156875328430324505824404152960244083427245360748079) (7849344267810077430508929536631811716177756706922613) := rfl
  have hInt19 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7849344267810077430508929536631811716177756706922613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26416997117990988763832299046196339029487998601457751641276434279404957228373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132854663433566837501281 : Int) * (1156875328430324505824404152960244083427245360748079 : Int) * (26416997117990988763832299046196339029487998601457751641276434279404957228373 : Int) = (153696282393207858732734343302090164714270919620078468509338547537280789199 : Int) * 3365503692623891149319521 * 7849344267810077430508929536631811716177756706922613 := rfl
  have hBridge23 : ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH3) = N3.frac (153696282393207858732734343302090164714270919620078468509338547537280789199) (26416997117990988763832299046196339029487998601457751641276434279404957228373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26416997117990988763832299046196339029487998601457751641276434279404957228373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (132084985589954943819161495230981695147439993007288758206382171397024786141865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26416997117990988763832299046196339029487998601457751641276434279404957228373 + (153696282393207858732734343302090164714270919620078468509338547537280789199 : Int) * 5) * (132084985589954943819161495230981695147439993007288758206382171397024786141865 : Int) = (27185478529957028057495970762706789853059353199558143983823127017091361174368 : Int) * 5 * 26416997117990988763832299046196339029487998601457751641276434279404957228373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH3)) = N3.frac (27185478529957028057495970762706789853059353199558143983823127017091361174368) (132084985589954943819161495230981695147439993007288758206382171397024786141865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132084985589954943819161495230981695147439993007288758206382171397024786141865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132084985589954943819161495230981695147439993007288758206382171397024786141865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27185478529957028057495970762706789853059353199558143983823127017091361174368 : Int) * 132084985589954943819161495230981695147439993007288758206382171397024786141865 = (27185478529957028057495970762706789853059353199558143983823127017091361174368 : Int) * 132084985589954943819161495230981695147439993007288758206382171397024786141865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH3)) = q11EdgeS004G001082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082E0LogY ^ 2) 2 3 q11EdgeS004G001082E0LogH3 q11EdgeS004G001082E0LogH2 q11EdgeS004G001082E0LogH3_exact hBridge32
theorem q11EdgeS004G001082E0LogH1_exact : hsum (q11EdgeS004G001082E0LogY ^ 2) 1 5 = q11EdgeS004G001082E0LogH1 := by
  have hBridge1 : q11EdgeS004G001082E0LogY = N3.frac (-364492336591) (1834530918961) := rfl
  have hInt2 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364492336591 : Int) * (-364492336591 : Int) * (3365503692623891149319521 : Int) = (132854663433566837501281 : Int) * 1834530918961 * 1834530918961 := rfl
  have hBridge6 : (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) = N3.frac (132854663433566837501281) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E0LogY ^ 2) = (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) := pow_two q11EdgeS004G001082E0LogY
  have hBridge8 : (q11EdgeS004G001082E0LogY ^ 2) = N3.frac (132854663433566837501281) (3365503692623891149319521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E0LogH1 = N3.frac (151789219848100169987455931410776232993722675081802684003789005086515872662577418903319310036770980963) (444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082E0LogH2 = N3.frac (27185478529957028057495970762706789853059353199558143983823127017091361174368) (132084985589954943819161495230981695147439993007288758206382171397024786141865) := rfl
  have hInt19 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (132084985589954943819161495230981695147439993007288758206382171397024786141865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132854663433566837501281 : Int) * (27185478529957028057495970762706789853059353199558143983823127017091361174368 : Int) * (444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665 : Int) = (3611717600377898319252614083321434699260918043240329832205998907346346351636332216633913854864365408 : Int) * 3365503692623891149319521 * 132084985589954943819161495230981695147439993007288758206382171397024786141865 := rfl
  have hBridge23 : ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH2) = N3.frac (3611717600377898319252614083321434699260918043240329832205998907346346351636332216633913854864365408) (444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665 + (3611717600377898319252614083321434699260918043240329832205998907346346351636332216633913854864365408 : Int) * 3) * (444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665 : Int) = (151789219848100169987455931410776232993722675081802684003789005086515872662577418903319310036770980963 : Int) * 3 * 444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH2)) = N3.frac (151789219848100169987455931410776232993722675081802684003789005086515872662577418903319310036770980963) (444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151789219848100169987455931410776232993722675081802684003789005086515872662577418903319310036770980963 : Int) * 444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665 = (151789219848100169987455931410776232993722675081802684003789005086515872662577418903319310036770980963 : Int) * 444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH2)) = q11EdgeS004G001082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082E0LogY ^ 2) 1 4 q11EdgeS004G001082E0LogH2 q11EdgeS004G001082E0LogH1 q11EdgeS004G001082E0LogH2_exact hBridge32
theorem q11EdgeS004G001082E0LogH0_exact : hsum (q11EdgeS004G001082E0LogY ^ 2) 0 6 = q11EdgeS004G001082E0LogH0 := by
  have hBridge1 : q11EdgeS004G001082E0LogY = N3.frac (-364492336591) (1834530918961) := rfl
  have hInt2 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364492336591 : Int) * (-364492336591 : Int) * (3365503692623891149319521 : Int) = (132854663433566837501281 : Int) * 1834530918961 * 1834530918961 := rfl
  have hBridge6 : (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) = N3.frac (132854663433566837501281) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E0LogY ^ 2) = (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) := pow_two q11EdgeS004G001082E0LogY
  have hBridge8 : (q11EdgeS004G001082E0LogY ^ 2) = N3.frac (132854663433566837501281) (3365503692623891149319521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E0LogH0 = N3.frac (1516241698651245739502031488685798927178510768846947874591140366153467381701432339994667359922090499565689130201305337350361068) (1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082E0LogH1 = N3.frac (151789219848100169987455931410776232993722675081802684003789005086515872662577418903319310036770980963) (444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665) := rfl
  have hInt19 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132854663433566837501281 : Int) * (151789219848100169987455931410776232993722675081802684003789005086515872662577418903319310036770980963 : Int) * (1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465 : Int) = (20165905715763031290253635070228890172931602920840094957541081243188778297578590219192539462033359462958735433057718139113603 : Int) * 3365503692623891149319521 * 444532506743166815004609951982364394883385271115687062514749018537508578932823260060056188545719846665 := rfl
  have hBridge23 : ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH1) = N3.frac (20165905715763031290253635070228890172931602920840094957541081243188778297578590219192539462033359462958735433057718139113603) (1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465 + (20165905715763031290253635070228890172931602920840094957541081243188778297578590219192539462033359462958735433057718139113603 : Int) * 1) * (1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465 : Int) = (1516241698651245739502031488685798927178510768846947874591140366153467381701432339994667359922090499565689130201305337350361068 : Int) * 1 * 1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH1)) = N3.frac (1516241698651245739502031488685798927178510768846947874591140366153467381701432339994667359922090499565689130201305337350361068) (1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1516241698651245739502031488685798927178510768846947874591140366153467381701432339994667359922090499565689130201305337350361068 : Int) * 1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465 = (1516241698651245739502031488685798927178510768846947874591140366153467381701432339994667359922090499565689130201305337350361068 : Int) * 1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082E0LogY ^ 2) * q11EdgeS004G001082E0LogH1)) = q11EdgeS004G001082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082E0LogY ^ 2) 0 5 q11EdgeS004G001082E0LogH1 q11EdgeS004G001082E0LogH0 q11EdgeS004G001082E0LogH1_exact hBridge32
theorem q11EdgeS004G001082E0LogP0_exact : (q11EdgeS004G001082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082E0LogP0 := by
  have hBridge1 : q11EdgeS004G001082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082E0LogP1_exact : (q11EdgeS004G001082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082E0LogP1 := by
  have hBridge1 : q11EdgeS004G001082E0LogP1 = N3.frac (132854663433566837501281) (3365503692623891149319521) := rfl
  have hBridge2 : q11EdgeS004G001082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082E0LogY = N3.frac (-364492336591) (1834530918961) := rfl
  have hInt4 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364492336591 : Int) * (-364492336591 : Int) * (3365503692623891149319521 : Int) = (132854663433566837501281 : Int) * 1834530918961 * 1834530918961 := rfl
  have hBridge8 : (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) = N3.frac (132854663433566837501281) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E0LogY ^ 2) = (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) := pow_two q11EdgeS004G001082E0LogY
  have hBridge10 : (q11EdgeS004G001082E0LogY ^ 2) = N3.frac (132854663433566837501281) (3365503692623891149319521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132854663433566837501281 : Int) * (3365503692623891149319521 : Int) = (132854663433566837501281 : Int) * 1 * 3365503692623891149319521 := rfl
  have hBridge15 : (q11EdgeS004G001082E0LogP0 * (q11EdgeS004G001082E0LogY ^ 2)) = N3.frac (132854663433566837501281) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132854663433566837501281 : Int) * 3365503692623891149319521 = (132854663433566837501281 : Int) * 3365503692623891149319521 := rfl
  have hBridge19 : (q11EdgeS004G001082E0LogP0 * (q11EdgeS004G001082E0LogY ^ 2)) = q11EdgeS004G001082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E0LogY ^ 2) 0 q11EdgeS004G001082E0LogP0 q11EdgeS004G001082E0LogP1 q11EdgeS004G001082E0LogP0_exact hBridge19
theorem q11EdgeS004G001082E0LogP2_exact : (q11EdgeS004G001082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082E0LogP2 := by
  have hBridge1 : q11EdgeS004G001082E0LogP2 = N3.frac (17650361596046321356397101227468204487676640961) (11326615105065046797271182592542296848741351669441) := rfl
  have hBridge2 : q11EdgeS004G001082E0LogP1 = N3.frac (132854663433566837501281) (3365503692623891149319521) := rfl
  have hBridge3 : q11EdgeS004G001082E0LogY = N3.frac (-364492336591) (1834530918961) := rfl
  have hInt4 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364492336591 : Int) * (-364492336591 : Int) * (3365503692623891149319521 : Int) = (132854663433566837501281 : Int) * 1834530918961 * 1834530918961 := rfl
  have hBridge8 : (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) = N3.frac (132854663433566837501281) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E0LogY ^ 2) = (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) := pow_two q11EdgeS004G001082E0LogY
  have hBridge10 : (q11EdgeS004G001082E0LogY ^ 2) = N3.frac (132854663433566837501281) (3365503692623891149319521) := hBridge9.trans hBridge8
  have hInt11 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11326615105065046797271182592542296848741351669441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132854663433566837501281 : Int) * (132854663433566837501281 : Int) * (11326615105065046797271182592542296848741351669441 : Int) = (17650361596046321356397101227468204487676640961 : Int) * 3365503692623891149319521 * 3365503692623891149319521 := rfl
  have hBridge15 : (q11EdgeS004G001082E0LogP1 * (q11EdgeS004G001082E0LogY ^ 2)) = N3.frac (17650361596046321356397101227468204487676640961) (11326615105065046797271182592542296848741351669441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11326615105065046797271182592542296848741351669441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11326615105065046797271182592542296848741351669441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17650361596046321356397101227468204487676640961 : Int) * 11326615105065046797271182592542296848741351669441 = (17650361596046321356397101227468204487676640961 : Int) * 11326615105065046797271182592542296848741351669441 := rfl
  have hBridge19 : (q11EdgeS004G001082E0LogP1 * (q11EdgeS004G001082E0LogY ^ 2)) = q11EdgeS004G001082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E0LogY ^ 2) 1 q11EdgeS004G001082E0LogP1 q11EdgeS004G001082E0LogP2 q11EdgeS004G001082E0LogP1_exact hBridge19
theorem q11EdgeS004G001082E0LogP3_exact : (q11EdgeS004G001082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082E0LogP3 := by
  have hBridge1 : q11EdgeS004G001082E0LogP3 = N3.frac (2344932849323487614145705944958511561443670026043306857032444614571041) (38119764961025957812167819691481008700559882541786077404439299104480457761) := rfl
  have hBridge2 : q11EdgeS004G001082E0LogP2 = N3.frac (17650361596046321356397101227468204487676640961) (11326615105065046797271182592542296848741351669441) := rfl
  have hBridge3 : q11EdgeS004G001082E0LogY = N3.frac (-364492336591) (1834530918961) := rfl
  have hInt4 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364492336591 : Int) * (-364492336591 : Int) * (3365503692623891149319521 : Int) = (132854663433566837501281 : Int) * 1834530918961 * 1834530918961 := rfl
  have hBridge8 : (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) = N3.frac (132854663433566837501281) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E0LogY ^ 2) = (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) := pow_two q11EdgeS004G001082E0LogY
  have hBridge10 : (q11EdgeS004G001082E0LogY ^ 2) = N3.frac (132854663433566837501281) (3365503692623891149319521) := hBridge9.trans hBridge8
  have hInt11 : (11326615105065046797271182592542296848741351669441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38119764961025957812167819691481008700559882541786077404439299104480457761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17650361596046321356397101227468204487676640961 : Int) * (132854663433566837501281 : Int) * (38119764961025957812167819691481008700559882541786077404439299104480457761 : Int) = (2344932849323487614145705944958511561443670026043306857032444614571041 : Int) * 11326615105065046797271182592542296848741351669441 * 3365503692623891149319521 := rfl
  have hBridge15 : (q11EdgeS004G001082E0LogP2 * (q11EdgeS004G001082E0LogY ^ 2)) = N3.frac (2344932849323487614145705944958511561443670026043306857032444614571041) (38119764961025957812167819691481008700559882541786077404439299104480457761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38119764961025957812167819691481008700559882541786077404439299104480457761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38119764961025957812167819691481008700559882541786077404439299104480457761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2344932849323487614145705944958511561443670026043306857032444614571041 : Int) * 38119764961025957812167819691481008700559882541786077404439299104480457761 = (2344932849323487614145705944958511561443670026043306857032444614571041 : Int) * 38119764961025957812167819691481008700559882541786077404439299104480457761 := rfl
  have hBridge19 : (q11EdgeS004G001082E0LogP2 * (q11EdgeS004G001082E0LogY ^ 2)) = q11EdgeS004G001082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E0LogY ^ 2) 2 q11EdgeS004G001082E0LogP2 q11EdgeS004G001082E0LogP3 q11EdgeS004G001082E0LogP2_exact hBridge19
theorem q11EdgeS004G001082E0LogP4_exact : (q11EdgeS004G001082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082E0LogP4 := by
  have hBridge1 : q11EdgeS004G001082E0LogP4 = N3.frac (311535264471186844596054194530116980871534150510995556791983142683983664131514227004103003521) (128292209738287681098011530153640518003862993106980393222149788899713875593888386741718957733252481) := rfl
  have hBridge2 : q11EdgeS004G001082E0LogP3 = N3.frac (2344932849323487614145705944958511561443670026043306857032444614571041) (38119764961025957812167819691481008700559882541786077404439299104480457761) := rfl
  have hBridge3 : q11EdgeS004G001082E0LogY = N3.frac (-364492336591) (1834530918961) := rfl
  have hInt4 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364492336591 : Int) * (-364492336591 : Int) * (3365503692623891149319521 : Int) = (132854663433566837501281 : Int) * 1834530918961 * 1834530918961 := rfl
  have hBridge8 : (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) = N3.frac (132854663433566837501281) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E0LogY ^ 2) = (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) := pow_two q11EdgeS004G001082E0LogY
  have hBridge10 : (q11EdgeS004G001082E0LogY ^ 2) = N3.frac (132854663433566837501281) (3365503692623891149319521) := hBridge9.trans hBridge8
  have hInt11 : (38119764961025957812167819691481008700559882541786077404439299104480457761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128292209738287681098011530153640518003862993106980393222149788899713875593888386741718957733252481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2344932849323487614145705944958511561443670026043306857032444614571041 : Int) * (132854663433566837501281 : Int) * (128292209738287681098011530153640518003862993106980393222149788899713875593888386741718957733252481 : Int) = (311535264471186844596054194530116980871534150510995556791983142683983664131514227004103003521 : Int) * 38119764961025957812167819691481008700559882541786077404439299104480457761 * 3365503692623891149319521 := rfl
  have hBridge15 : (q11EdgeS004G001082E0LogP3 * (q11EdgeS004G001082E0LogY ^ 2)) = N3.frac (311535264471186844596054194530116980871534150510995556791983142683983664131514227004103003521) (128292209738287681098011530153640518003862993106980393222149788899713875593888386741718957733252481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128292209738287681098011530153640518003862993106980393222149788899713875593888386741718957733252481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128292209738287681098011530153640518003862993106980393222149788899713875593888386741718957733252481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (311535264471186844596054194530116980871534150510995556791983142683983664131514227004103003521 : Int) * 128292209738287681098011530153640518003862993106980393222149788899713875593888386741718957733252481 = (311535264471186844596054194530116980871534150510995556791983142683983664131514227004103003521 : Int) * 128292209738287681098011530153640518003862993106980393222149788899713875593888386741718957733252481 := rfl
  have hBridge19 : (q11EdgeS004G001082E0LogP3 * (q11EdgeS004G001082E0LogY ^ 2)) = q11EdgeS004G001082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E0LogY ^ 2) 3 q11EdgeS004G001082E0LogP3 q11EdgeS004G001082E0LogP4 q11EdgeS004G001082E0LogP3_exact hBridge19
theorem q11EdgeS004G001082E0LogP5_exact : (q11EdgeS004G001082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082E0LogP5 := by
  have hBridge1 : q11EdgeS004G001082E0LogP5 = N3.frac (41388912709006760835739817900937907293225279183841727754894069304617927030754099873276594712248776908643590785010401) (431767905609085918675837764391217903897714045000319705521962275587381992324344516529718562903335393969041960972077234981601) := rfl
  have hBridge2 : q11EdgeS004G001082E0LogP4 = N3.frac (311535264471186844596054194530116980871534150510995556791983142683983664131514227004103003521) (128292209738287681098011530153640518003862993106980393222149788899713875593888386741718957733252481) := rfl
  have hBridge3 : q11EdgeS004G001082E0LogY = N3.frac (-364492336591) (1834530918961) := rfl
  have hInt4 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364492336591 : Int) * (-364492336591 : Int) * (3365503692623891149319521 : Int) = (132854663433566837501281 : Int) * 1834530918961 * 1834530918961 := rfl
  have hBridge8 : (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) = N3.frac (132854663433566837501281) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E0LogY ^ 2) = (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) := pow_two q11EdgeS004G001082E0LogY
  have hBridge10 : (q11EdgeS004G001082E0LogY ^ 2) = N3.frac (132854663433566837501281) (3365503692623891149319521) := hBridge9.trans hBridge8
  have hInt11 : (128292209738287681098011530153640518003862993106980393222149788899713875593888386741718957733252481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431767905609085918675837764391217903897714045000319705521962275587381992324344516529718562903335393969041960972077234981601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311535264471186844596054194530116980871534150510995556791983142683983664131514227004103003521 : Int) * (132854663433566837501281 : Int) * (431767905609085918675837764391217903897714045000319705521962275587381992324344516529718562903335393969041960972077234981601 : Int) = (41388912709006760835739817900937907293225279183841727754894069304617927030754099873276594712248776908643590785010401 : Int) * 128292209738287681098011530153640518003862993106980393222149788899713875593888386741718957733252481 * 3365503692623891149319521 := rfl
  have hBridge15 : (q11EdgeS004G001082E0LogP4 * (q11EdgeS004G001082E0LogY ^ 2)) = N3.frac (41388912709006760835739817900937907293225279183841727754894069304617927030754099873276594712248776908643590785010401) (431767905609085918675837764391217903897714045000319705521962275587381992324344516529718562903335393969041960972077234981601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431767905609085918675837764391217903897714045000319705521962275587381992324344516529718562903335393969041960972077234981601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431767905609085918675837764391217903897714045000319705521962275587381992324344516529718562903335393969041960972077234981601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41388912709006760835739817900937907293225279183841727754894069304617927030754099873276594712248776908643590785010401 : Int) * 431767905609085918675837764391217903897714045000319705521962275587381992324344516529718562903335393969041960972077234981601 = (41388912709006760835739817900937907293225279183841727754894069304617927030754099873276594712248776908643590785010401 : Int) * 431767905609085918675837764391217903897714045000319705521962275587381992324344516529718562903335393969041960972077234981601 := rfl
  have hBridge19 : (q11EdgeS004G001082E0LogP4 * (q11EdgeS004G001082E0LogY ^ 2)) = q11EdgeS004G001082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E0LogY ^ 2) 4 q11EdgeS004G001082E0LogP4 q11EdgeS004G001082E0LogP5 q11EdgeS004G001082E0LogP4_exact hBridge19
theorem q11EdgeS004G001082E0LogP6_exact : (q11EdgeS004G001082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082E0LogP6 := by
  have hBridge1 : q11EdgeS004G001082E0LogP6 = N3.frac (5498710067836370266414450121761280538132806104773178716249658764023557068592464645841540583025473162456618076202481030870937405972435823681) (1453116480683862342918478818862179711129108390696992839994505481392041405260846441211823213831151998639568153167595731116194397032065131948105133121) := rfl
  have hBridge2 : q11EdgeS004G001082E0LogP5 = N3.frac (41388912709006760835739817900937907293225279183841727754894069304617927030754099873276594712248776908643590785010401) (431767905609085918675837764391217903897714045000319705521962275587381992324344516529718562903335393969041960972077234981601) := rfl
  have hBridge3 : q11EdgeS004G001082E0LogY = N3.frac (-364492336591) (1834530918961) := rfl
  have hInt4 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364492336591 : Int) * (-364492336591 : Int) * (3365503692623891149319521 : Int) = (132854663433566837501281 : Int) * 1834530918961 * 1834530918961 := rfl
  have hBridge8 : (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) = N3.frac (132854663433566837501281) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E0LogY ^ 2) = (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) := pow_two q11EdgeS004G001082E0LogY
  have hBridge10 : (q11EdgeS004G001082E0LogY ^ 2) = N3.frac (132854663433566837501281) (3365503692623891149319521) := hBridge9.trans hBridge8
  have hInt11 : (431767905609085918675837764391217903897714045000319705521962275587381992324344516529718562903335393969041960972077234981601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1453116480683862342918478818862179711129108390696992839994505481392041405260846441211823213831151998639568153167595731116194397032065131948105133121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41388912709006760835739817900937907293225279183841727754894069304617927030754099873276594712248776908643590785010401 : Int) * (132854663433566837501281 : Int) * (1453116480683862342918478818862179711129108390696992839994505481392041405260846441211823213831151998639568153167595731116194397032065131948105133121 : Int) = (5498710067836370266414450121761280538132806104773178716249658764023557068592464645841540583025473162456618076202481030870937405972435823681 : Int) * 431767905609085918675837764391217903897714045000319705521962275587381992324344516529718562903335393969041960972077234981601 * 3365503692623891149319521 := rfl
  have hBridge15 : (q11EdgeS004G001082E0LogP5 * (q11EdgeS004G001082E0LogY ^ 2)) = N3.frac (5498710067836370266414450121761280538132806104773178716249658764023557068592464645841540583025473162456618076202481030870937405972435823681) (1453116480683862342918478818862179711129108390696992839994505481392041405260846441211823213831151998639568153167595731116194397032065131948105133121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1453116480683862342918478818862179711129108390696992839994505481392041405260846441211823213831151998639568153167595731116194397032065131948105133121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1453116480683862342918478818862179711129108390696992839994505481392041405260846441211823213831151998639568153167595731116194397032065131948105133121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5498710067836370266414450121761280538132806104773178716249658764023557068592464645841540583025473162456618076202481030870937405972435823681 : Int) * 1453116480683862342918478818862179711129108390696992839994505481392041405260846441211823213831151998639568153167595731116194397032065131948105133121 = (5498710067836370266414450121761280538132806104773178716249658764023557068592464645841540583025473162456618076202481030870937405972435823681 : Int) * 1453116480683862342918478818862179711129108390696992839994505481392041405260846441211823213831151998639568153167595731116194397032065131948105133121 := rfl
  have hBridge19 : (q11EdgeS004G001082E0LogP5 * (q11EdgeS004G001082E0LogY ^ 2)) = q11EdgeS004G001082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E0LogY ^ 2) 5 q11EdgeS004G001082E0LogP5 q11EdgeS004G001082E0LogP6 q11EdgeS004G001082E0LogP5_exact hBridge19
def q11EdgeS004G001082E0LogPositive : QI := ⟨((1843569728215 : Rat) / 1099511627776), ((460892432915 : Rat) / 274877906944)⟩
theorem q11EdgeS004G001082E0LogPositive_exact : logPos q11EdgeS004G001082E0LogArgument q11EdgeS004G001082E0LogK = q11EdgeS004G001082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082E0LogArgument q11EdgeS004G001082E0LogK q11EdgeS004G001082E0LogDown q11EdgeS004G001082E0LogUp q11EdgeS004G001082E0LogY q11EdgeS004G001082E0LogH0 q11EdgeS004G001082E0LogP6 q11EdgeS004G001082E0LogPositive
    q11EdgeS004G001082E0LogDown_exact q11EdgeS004G001082E0LogUp_exact q11EdgeS004G001082E0LogY_exact q11EdgeS004G001082E0LogH0_exact q11EdgeS004G001082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082E0LogDown = N3.frac (735019291185) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082E0LogUp = N3.frac (367509645593) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G001082E0LogY = N3.frac (-364492336591) (1834530918961) := rfl
  have hBridge7 : q11EdgeS004G001082E0LogH0 = N3.frac (1516241698651245739502031488685798927178510768846947874591140366153467381701432339994667359922090499565689130201305337350361068) (1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465) := rfl
  have hBridge8 : q11EdgeS004G001082E0LogP6 = N3.frac (5498710067836370266414450121761280538132806104773178716249658764023557068592464645841540583025473162456618076202481030870937405972435823681) (1453116480683862342918478818862179711129108390696992839994505481392041405260846441211823213831151998639568153167595731116194397032065131948105133121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735019291185 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735019291184 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834530918961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834530918960 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364492336591 : Int) * 1 < (0 : Int) * 1834530918961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364492336590 rfl
  have hBridge16 : q11EdgeS004G001082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G001082E0LogY) = N3.frac (364492336591) (1834530918961) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364492336591) (1834530918961))
  have hInt18 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2744597299249237844479877846796959836405701923950458403593158176018485866737007482184447569798705110027231517059419611495210209953631683865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364492336591 : Int) * (1516241698651245739502031488685798927178510768846947874591140366153467381701432339994667359922090499565689130201305337350361068 : Int) * (2744597299249237844479877846796959836405701923950458403593158176018485866737007482184447569798705110027231517059419611495210209953631683865 : Int) = (-552658479578099452804029166102345030806896445100679921668505990846536616852857950736149046497803953904060501760204208609072610492838239188 : Int) * 1834530918961 * 1496075792935482708211777853615570037005579165926107779633599284910278603403853749775474820460057140102730394768247619211247465 := rfl
  have hBridge22 : (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogH0) = N3.frac (-552658479578099452804029166102345030806896445100679921668505990846536616852857950736149046497803953904060501760204208609072610492838239188) (2744597299249237844479877846796959836405701923950458403593158176018485866737007482184447569798705110027231517059419611495210209953631683865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2744597299249237844479877846796959836405701923950458403593158176018485866737007482184447569798705110027231517059419611495210209953631683865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2744597299249237844479877846796959836405701923950458403593158176018485866737007482184447569798705110027231517059419611495210209953631683865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-552658479578099452804029166102345030806896445100679921668505990846536616852857950736149046497803953904060501760204208609072610492838239188 : Int) * (2744597299249237844479877846796959836405701923950458403593158176018485866737007482184447569798705110027231517059419611495210209953631683865 : Int) = (-1105316959156198905608058332204690061613792890201359843337011981693073233705715901472298092995607907808121003520408417218145220985676478376 : Int) * 1 * 2744597299249237844479877846796959836405701923950458403593158176018485866737007482184447569798705110027231517059419611495210209953631683865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogH0)) = N3.frac (-1105316959156198905608058332204690061613792890201359843337011981693073233705715901472298092995607907808121003520408417218145220985676478376) (2744597299249237844479877846796959836405701923950458403593158176018485866737007482184447569798705110027231517059419611495210209953631683865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1453116480683862342918478818862179711129108390696992839994505481392041405260846441211823213831151998639568153167595731116194397032065131948105133121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2665787112666340189677059458275448405865212734901930098054357374968893404704942441709032502927935681553518785846738999651532769456353737496363030027109368007281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364492336591 : Int) * (5498710067836370266414450121761280538132806104773178716249658764023557068592464645841540583025473162456618076202481030870937405972435823681 : Int) * (2665787112666340189677059458275448405865212734901930098054357374968893404704942441709032502927935681553518785846738999651532769456353737496363030027109368007281 : Int) = (2004237680862134714257640096487193599656280373400325068352267903405367404498501898298342418638107145057174860266729602973502378857397491913281380611471 : Int) * 1834530918961 * 1453116480683862342918478818862179711129108390696992839994505481392041405260846441211823213831151998639568153167595731116194397032065131948105133121 := rfl
  have hBridge32 : ((-q11EdgeS004G001082E0LogY) * q11EdgeS004G001082E0LogP6) = N3.frac (2004237680862134714257640096487193599656280373400325068352267903405367404498501898298342418638107145057174860266729602973502378857397491913281380611471) (2665787112666340189677059458275448405865212734901930098054357374968893404704942441709032502927935681553518785846738999651532769456353737496363030027109368007281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834530918961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364492336591 : Int) * (-364492336591 : Int) * (3365503692623891149319521 : Int) = (132854663433566837501281 : Int) * 1834530918961 * 1834530918961 := rfl
  have hBridge37 : (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) = N3.frac (132854663433566837501281) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G001082E0LogY ^ 2) = (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogY) := pow_two q11EdgeS004G001082E0LogY
  have hBridge39 : (q11EdgeS004G001082E0LogY ^ 2) = N3.frac (132854663433566837501281) (3365503692623891149319521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3365503692623891149319521 - (132854663433566837501281 : Int) * 1) * (3365503692623891149319521 : Int) = (3232649029190324311818240 : Int) * 1 * 3365503692623891149319521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G001082E0LogY ^ 2)) = N3.frac (3232649029190324311818240) (3365503692623891149319521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2665787112666340189677059458275448405865212734901930098054357374968893404704942441709032502927935681553518785846738999651532769456353737496363030027109368007281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3365503692623891149319521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2560554053372708438425899404228068471495498228468575340308271233708750436213105751066266631532087318974612832741856923911702517602859066028645977332420066672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3232649029190324311818240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2004237680862134714257640096487193599656280373400325068352267903405367404498501898298342418638107145057174860266729602973502378857397491913281380611471 : Int) * 3365503692623891149319521 * (2560554053372708438425899404228068471495498228468575340308271233708750436213105751066266631532087318974612832741856923911702517602859066028645977332420066672640 : Int) = (2004237680862134714257640096487193599656280373400325068352267903405367404498501898298342418638107145057174860266729602973502378857397491913281380611471 : Int) * 2665787112666340189677059458275448405865212734901930098054357374968893404704942441709032502927935681553518785846738999651532769456353737496363030027109368007281 * (3232649029190324311818240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G001082E0LogY) * q11EdgeS004G001082E0LogP6) / ((1 : Rat) - (q11EdgeS004G001082E0LogY ^ 2))) = N3.frac (2004237680862134714257640096487193599656280373400325068352267903405367404498501898298342418638107145057174860266729602973502378857397491913281380611471) (2560554053372708438425899404228068471495498228468575340308271233708750436213105751066266631532087318974612832741856923911702517602859066028645977332420066672640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2560554053372708438425899404228068471495498228468575340308271233708750436213105751066266631532087318974612832741856923911702517602859066028645977332420066672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1280277026686354219212949702114034235747749114234287670154135616854375218106552875533133315766043659487306416370928461955851258801429533014322988666210033336320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2004237680862134714257640096487193599656280373400325068352267903405367404498501898298342418638107145057174860266729602973502378857397491913281380611471 : Int) * (1280277026686354219212949702114034235747749114234287670154135616854375218106552875533133315766043659487306416370928461955851258801429533014322988666210033336320 : Int) = (2004237680862134714257640096487193599656280373400325068352267903405367404498501898298342418638107145057174860266729602973502378857397491913281380611471 : Int) * 1 * 2560554053372708438425899404228068471495498228468575340308271233708750436213105751066266631532087318974612832741856923911702517602859066028645977332420066672640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G001082E0LogY) * q11EdgeS004G001082E0LogP6) / ((1 : Rat) - (q11EdgeS004G001082E0LogY ^ 2)))) = N3.frac (2004237680862134714257640096487193599656280373400325068352267903405367404498501898298342418638107145057174860266729602973502378857397491913281380611471) (1280277026686354219212949702114034235747749114234287670154135616854375218106552875533133315766043659487306416370928461955851258801429533014322988666210033336320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G001082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G001082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G001082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G001082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367509645593 : Int) * 1099511627776 - (735019291185 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G001082E0LogUp - q11EdgeS004G001082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735019291185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735019291185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735019291185 : Int) = (1 : Int) * 1099511627776 * (735019291185 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G001082E0LogUp - q11EdgeS004G001082E0LogDown) / q11EdgeS004G001082E0LogDown) = N3.frac (1) (735019291185) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2744597299249237844479877846796959836405701923950458403593158176018485866737007482184447569798705110027231517059419611495210209953631683865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1280277026686354219212949702114034235747749114234287670154135616854375218106552875533133315766043659487306416370928461955851258801429533014322988666210033336320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (295743993164547824638191381188341908457730045388120451805605327493360675382613714248153795941956085341567782181684474711801640783130222126308610381894517700689920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1105316959156198905608058332204690061613792890201359843337011981693073233705715901472298092995607907808121003520408417218145220985676478376 : Int) * 1280277026686354219212949702114034235747749114234287670154135616854375218106552875533133315766043659487306416370928461955851258801429533014322988666210033336320 - (2004237680862134714257640096487193599656280373400325068352267903405367404498501898298342418638107145057174860266729602973502378857397491913281380611471 : Int) * 2744597299249237844479877846796959836405701923950458403593158176018485866737007482184447569798705110027231517059419611495210209953631683865) * (295743993164547824638191381188341908457730045388120451805605327493360675382613714248153795941956085341567782181684474711801640783130222126308610381894517700689920 : Int) = (-119103393628441828983725974624369085207581126727430359188212632799574698666347471813234161812838018831980752942781133264555580492429732846623242603272616274662409 : Int) * 2744597299249237844479877846796959836405701923950458403593158176018485866737007482184447569798705110027231517059419611495210209953631683865 * 1280277026686354219212949702114034235747749114234287670154135616854375218106552875533133315766043659487306416370928461955851258801429533014322988666210033336320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082E0LogY) * q11EdgeS004G001082E0LogP6) / ((1 : Rat) - (q11EdgeS004G001082E0LogY ^ 2))))) = N3.frac (-119103393628441828983725974624369085207581126727430359188212632799574698666347471813234161812838018831980752942781133264555580492429732846623242603272616274662409) (295743993164547824638191381188341908457730045388120451805605327493360675382613714248153795941956085341567782181684474711801640783130222126308610381894517700689920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G001082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (295743993164547824638191381188341908457730045388120451805605327493360675382613714248153795941956085341567782181684474711801640783130222126308610381894517700689920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (28204345051245481933421266669115248533032421625911755734024555920921390093098994660201434702106102499157694070976684065990604475319883549338208234967662592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-119103393628441828983725974624369085207581126727430359188212632799574698666347471813234161812838018831980752942781133264555580492429732846623242603272616274662409 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 295743993164547824638191381188341908457730045388120451805605327493360675382613714248153795941956085341567782181684474711801640783130222126308610381894517700689920) * (28204345051245481933421266669115248533032421625911755734024555920921390093098994660201434702106102499157694070976684065990604475319883549338208234967662592000000000000000000000 : Int) = (47290702005405078713206314837877524376545541096913199368558575702904710601947332433601370147529524827215711554328544654946288785978701326538507838389735338152043347643203920967 : Int) * 295743993164547824638191381188341908457730045388120451805605327493360675382613714248153795941956085341567782181684474711801640783130222126308610381894517700689920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082E0LogY) * q11EdgeS004G001082E0LogP6) / ((1 : Rat) - (q11EdgeS004G001082E0LogY ^ 2))))) + ((q11EdgeS004G001082E0LogK : Rat) * L2.lo)) = N3.frac (47290702005405078713206314837877524376545541096913199368558575702904710601947332433601370147529524827215711554328544654946288785978701326538507838389735338152043347643203920967) (28204345051245481933421266669115248533032421625911755734024555920921390093098994660201434702106102499157694070976684065990604475319883549338208234967662592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2744597299249237844479877846796959836405701923950458403593158176018485866737007482184447569798705110027231517059419611495210209953631683865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1280277026686354219212949702114034235747749114234287670154135616854375218106552875533133315766043659487306416370928461955851258801429533014322988666210033336320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (295743993164547824638191381188341908457730045388120451805605327493360675382613714248153795941956085341567782181684474711801640783130222126308610381894517700689920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1105316959156198905608058332204690061613792890201359843337011981693073233705715901472298092995607907808121003520408417218145220985676478376 : Int) * 1280277026686354219212949702114034235747749114234287670154135616854375218106552875533133315766043659487306416370928461955851258801429533014322988666210033336320 + (2004237680862134714257640096487193599656280373400325068352267903405367404498501898298342418638107145057174860266729602973502378857397491913281380611471 : Int) * 2744597299249237844479877846796959836405701923950458403593158176018485866737007482184447569798705110027231517059419611495210209953631683865) * (295743993164547824638191381188341908457730045388120451805605327493360675382613714248153795941956085341567782181684474711801640783130222126308610381894517700689920 : Int) = (-119103392702484020425419736637339360630497683686228826677262451220826927293067730934926284799003821421175251926366347821326503918671633814505601339336618432162807 : Int) * 2744597299249237844479877846796959836405701923950458403593158176018485866737007482184447569798705110027231517059419611495210209953631683865 * 1280277026686354219212949702114034235747749114234287670154135616854375218106552875533133315766043659487306416370928461955851258801429533014322988666210033336320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082E0LogY) * q11EdgeS004G001082E0LogP6) / ((1 : Rat) - (q11EdgeS004G001082E0LogY ^ 2))))) = N3.frac (-119103392702484020425419736637339360630497683686228826677262451220826927293067730934926284799003821421175251926366347821326503918671633814505601339336618432162807) (295743993164547824638191381188341908457730045388120451805605327493360675382613714248153795941956085341567782181684474711801640783130222126308610381894517700689920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (295743993164547824638191381188341908457730045388120451805605327493360675382613714248153795941956085341567782181684474711801640783130222126308610381894517700689920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735019291185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (59148798632909564927638276237668381691546009077624090361121065498672135076522742849630759188391217068313556436336894942360328156626044425261722076378903540137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-119103392702484020425419736637339360630497683686228826677262451220826927293067730934926284799003821421175251926366347821326503918671633814505601339336618432162807 : Int) * 735019291185 + (1 : Int) * 295743993164547824638191381188341908457730045388120451805605327493360675382613714248153795941956085341567782181684474711801640783130222126308610381894517700689920) * (59148798632909564927638276237668381691546009077624090361121065498672135076522742849630759188391217068313556436336894942360328156626044425261722076378903540137984 : Int) = (-23820678540416331641241623517198233405368620277045911255785006951372956346256993426398514098189145263761965008415054884131732453869022333589829273461745713498315 : Int) * 295743993164547824638191381188341908457730045388120451805605327493360675382613714248153795941956085341567782181684474711801640783130222126308610381894517700689920 * 735019291185 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082E0LogY) * q11EdgeS004G001082E0LogP6) / ((1 : Rat) - (q11EdgeS004G001082E0LogY ^ 2))))) + ((q11EdgeS004G001082E0LogUp - q11EdgeS004G001082E0LogDown) / q11EdgeS004G001082E0LogDown)) = N3.frac (-23820678540416331641241623517198233405368620277045911255785006951372956346256993426398514098189145263761965008415054884131732453869022333589829273461745713498315) (59148798632909564927638276237668381691546009077624090361121065498672135076522742849630759188391217068313556436336894942360328156626044425261722076378903540137984) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G001082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (59148798632909564927638276237668381691546009077624090361121065498672135076522742849630759188391217068313556436336894942360328156626044425261722076378903540137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (28204345051245481933421266669115248533032421625911755734024555920921390093098994660201434702106102499157694070976684065990604475319883549338208234967662592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-23820678540416331641241623517198233405368620277045911255785006951372956346256993426398514098189145263761965008415054884131732453869022333589829273461745713498315 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 59148798632909564927638276237668381691546009077624090361121065498672135076522742849630759188391217068313556436336894942360328156626044425261722076378903540137984) * (28204345051245481933421266669115248533032421625911755734024555920921390093098994660201434702106102499157694070976684065990604475319883549338208234967662592000000000000000000000 : Int) = (47290702093749668974513562859754008451581837892354429058601146597038686421580751533764035833949978247465210807461529493424531809815759832818405638674433669369786251461876439993 : Int) * 59148798632909564927638276237668381691546009077624090361121065498672135076522742849630759188391217068313556436336894942360328156626044425261722076378903540137984 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082E0LogY) * q11EdgeS004G001082E0LogP6) / ((1 : Rat) - (q11EdgeS004G001082E0LogY ^ 2))))) + ((q11EdgeS004G001082E0LogUp - q11EdgeS004G001082E0LogDown) / q11EdgeS004G001082E0LogDown)) + ((q11EdgeS004G001082E0LogK : Rat) * L2.hi)) = N3.frac (47290702093749668974513562859754008451581837892354429058601146597038686421580751533764035833949978247465210807461529493424531809815759832818405638674433669369786251461876439993) (28204345051245481933421266669115248533032421625911755734024555920921390093098994660201434702106102499157694070976684065990604475319883549338208234967662592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (28204345051245481933421266669115248533032421625911755734024555920921390093098994660201434702106102499157694070976684065990604475319883549338208234967662592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1843569728215 : Int) * 28204345051245481933421266669115248533032421625911755734024555920921390093098994660201434702106102499157694070976684065990604475319883549338208234967662592000000000000000000000 ≤ (47290702005405078713206314837877524376545541096913199368558575702904710601947332433601370147529524827215711554328544654946288785978701326538507838389735338152043347643203920967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25972270970745377235221295625948460596312486554736538635765559050809146692746677899264235326669832125266829120878415612576390569995162079624460294120543667691396406331825979392 rfl
  have hInt115 : (47290702005405078713206314837877524376545541096913199368558575702904710601947332433601370147529524827215711554328544654946288785978701326538507838389735338152043347643203920967 : Int) * 1099511627776 < ((1843569728215 : Int)+1) * 28204345051245481933421266669115248533032421625911755734024555920921390093098994660201434702106102499157694070976684065990604475319883549338208234967662592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2232074080500104698199971043166787936719935071175217098258996870112243400352316760937199375436270373890864950098268453414213905324721469713747940847118924308603593668174020607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082E0LogY) * q11EdgeS004G001082E0LogP6) / ((1 : Rat) - (q11EdgeS004G001082E0LogY ^ 2))))) + ((q11EdgeS004G001082E0LogK : Rat) * L2.lo))) = N3.frac (1843569728215) 1099511627776 := root129_rdn_cert (1843569728215 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (28204345051245481933421266669115248533032421625911755734024555920921390093098994660201434702106102499157694070976684065990604475319883549338208234967662592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1843569731660 : Int)-1) * 28204345051245481933421266669115248533032421625911755734024555920921390093098994660201434702106102499157694070976684065990604475319883549338208234967662592000000000000000000000 < (47290702093749668974513562859754008451581837892354429058601146597038686421580751533764035833949978247465210807461529493424531809815759832818405638674433669369786251461876439993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26112157894995060732747950551932928671291359556456853200322490669306080488070803424976240111766348887312876229919918240535145199873766816785717447821873290033024144087416045567 rfl
  have hInt119 : (47290702093749668974513562859754008451581837892354429058601146597038686421580751533764035833949978247465210807461529493424531809815759832818405638674433669369786251461876439993 : Int) * 1099511627776 ≤ (1843569731660 : Int) * 28204345051245481933421266669115248533032421625911755734024555920921390093098994660201434702106102499157694070976684065990604475319883549338208234967662592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2092187156250421200673316117182319861741062069454902533702065251615309605028191235225194590339753611844817841056765825455459275446116732552490787145789301966975855912583954432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082E0LogY) * q11EdgeS004G001082E0LogP6) / ((1 : Rat) - (q11EdgeS004G001082E0LogY ^ 2))))) + ((q11EdgeS004G001082E0LogUp - q11EdgeS004G001082E0LogDown) / q11EdgeS004G001082E0LogDown)) + ((q11EdgeS004G001082E0LogK : Rat) * L2.hi))) = N3.frac (1843569731660) 1099511627776 := root129_rup_cert (1843569731660 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G001082E0LogPositive.lo = N3.frac (1843569728215) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G001082E0LogPositive.hi = N3.frac (460892432915) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1843569728215 : Int) * 1099511627776 = (1843569728215 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082E0LogY) * q11EdgeS004G001082E0LogP6) / ((1 : Rat) - (q11EdgeS004G001082E0LogY ^ 2))))) + ((q11EdgeS004G001082E0LogK : Rat) * L2.lo))) = q11EdgeS004G001082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1843569731660 : Int) * 274877906944 = (460892432915 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G001082E0LogY * q11EdgeS004G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082E0LogY) * q11EdgeS004G001082E0LogP6) / ((1 : Rat) - (q11EdgeS004G001082E0LogY ^ 2))))) + ((q11EdgeS004G001082E0LogUp - q11EdgeS004G001082E0LogDown) / q11EdgeS004G001082E0LogDown)) + ((q11EdgeS004G001082E0LogK : Rat) * L2.hi))) = q11EdgeS004G001082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G001082E0LogValue : QI := ⟨((1843569728215 : Rat) / 1099511627776), ((460892432915 : Rat) / 274877906944)⟩
theorem q11EdgeS004G001082E0LogValue_exact : logI q11EdgeS004G001082E0LogArgument = q11EdgeS004G001082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082E0LogArgument q11EdgeS004G001082E0LogK q11EdgeS004G001082E0LogPositive q11EdgeS004G001082E0LogValue q11EdgeS004G001082E0LogK_exact q11EdgeS004G001082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082E0LogArgument = N3.frac (152429596141875207478135672028958750704527441) (28502332419199200701929519139095086025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt7 : (0 : Int) * 28502332419199200701929519139095086025000000 < (152429596141875207478135672028958750704527441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152429596141875207478135672028958750704527440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082E0LogPositive.lo = N3.frac (1843569728215) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G001082E0LogPositive.hi = N3.frac (460892432915) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G001082E0LogValue.lo = N3.frac (1843569728215) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G001082E0LogValue.hi = N3.frac (460892432915) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1843569728215 : Int) * 1099511627776 = (1843569728215 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G001082E0LogPositive.lo = q11EdgeS004G001082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (460892432915 : Int) * 274877906944 = (460892432915 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G001082E0LogPositive.hi = q11EdgeS004G001082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082E0AtanMagnitude : Rat := ((11981118612592591262729 : Rat) / 2980334365950000000000)
def q11EdgeS004G001082E0AtanReduced : Rat := ((2980334365950000000000 : Rat) / 11981118612592591262729)
def q11EdgeS004G001082E0AtanRatio : Rat := ((-59781148792591262729 : Rat) / 50904808816320365050916)
def q11EdgeS004G001082E0AtanDown : Rat := ((-645617475 : Rat) / 549755813888)
def q11EdgeS004G001082E0AtanUp : Rat := ((-1291234949 : Rat) / 1099511627776)
def q11EdgeS004G001082E0AtanIndex : Nat := 1
theorem q11EdgeS004G001082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082E0AtanArgument = q11EdgeS004G001082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082E0AtanArgument = N3.frac (11981118612592591262729) (2980334365950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt5 : (0 : Int) * 2980334365950000000000 ≤ (11981118612592591262729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11981118612592591262729 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082E0AtanMagnitude = N3.frac (11981118612592591262729) (2980334365950000000000) := rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11981118612592591262729 : Int) * 2980334365950000000000 = (11981118612592591262729 : Int) * 2980334365950000000000 := rfl
  have hBridge11 : q11EdgeS004G001082E0AtanArgument = q11EdgeS004G001082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082E0AtanMagnitude = q11EdgeS004G001082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G001082E0AtanMagnitude = N3.frac (11981118612592591262729) (2980334365950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt5 : (1 : Int) * 2980334365950000000000 < (11981118612592591262729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9000784246642591262728 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G001082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11981118612592591262729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11981118612592591262729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2980334365950000000000 * (11981118612592591262729 : Int) = (2980334365950000000000 : Int) * 1 * (11981118612592591262729 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G001082E0AtanMagnitude) = N3.frac (2980334365950000000000) (11981118612592591262729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G001082E0AtanReduced = N3.frac (2980334365950000000000) (11981118612592591262729) := rfl
  have hInt14 : (11981118612592591262729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11981118612592591262729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2980334365950000000000 : Int) * 11981118612592591262729 = (2980334365950000000000 : Int) * 11981118612592591262729 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G001082E0AtanMagnitude) = q11EdgeS004G001082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G001082E0AtanIndex_exact : atIdx q11EdgeS004G001082E0AtanReduced = q11EdgeS004G001082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G001082E0AtanReduced = N3.frac (2980334365950000000000) (11981118612592591262729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11981118612592591262729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11981118612592591262728 rfl
  have hInt12 : (1 : Int) * 11981118612592591262729 ≤ (2980334365950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11861556315007408737271 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (11981118612592591262729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11981118612592591262728 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2980334365950000000000 : Int) * 8 < (3 : Int) * 11981118612592591262729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12100680910177773788186 rfl
  have hBridge25 : q11EdgeS004G001082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G001082E0AtanIndex]
theorem q11EdgeS004G001082E0AtanRatio_exact : (q11EdgeS004G001082E0AtanReduced - (q11EdgeS004G001082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082E0AtanReduced * ((q11EdgeS004G001082E0AtanIndex : Rat) / 4)) = q11EdgeS004G001082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G001082E0AtanReduced = N3.frac (2980334365950000000000) (11981118612592591262729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G001082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G001082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G001082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11981118612592591262729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47924474450370365050916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2980334365950000000000 : Int) * 4 - (1 : Int) * 11981118612592591262729) * (47924474450370365050916 : Int) = (-59781148792591262729 : Int) * 11981118612592591262729 * 4 := rfl
  have hBridge16 : (q11EdgeS004G001082E0AtanReduced - ((q11EdgeS004G001082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-59781148792591262729) (47924474450370365050916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11981118612592591262729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11981118612592591262729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2980334365950000000000 : Int) * (1 : Int) * (11981118612592591262729 : Int) = (745083591487500000000 : Int) * 11981118612592591262729 * 4 := rfl
  have hBridge22 : (q11EdgeS004G001082E0AtanReduced * ((q11EdgeS004G001082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (745083591487500000000) (11981118612592591262729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11981118612592591262729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11981118612592591262729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11981118612592591262729 + (745083591487500000000 : Int) * 1) * (11981118612592591262729 : Int) = (12726202204080091262729 : Int) * 1 * 11981118612592591262729 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082E0AtanReduced * ((q11EdgeS004G001082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12726202204080091262729) (11981118612592591262729) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47924474450370365050916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11981118612592591262729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50904808816320365050916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12726202204080091262729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-59781148792591262729 : Int) * 11981118612592591262729 * (50904808816320365050916 : Int) = (-59781148792591262729 : Int) * 47924474450370365050916 * (12726202204080091262729 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082E0AtanReduced - ((q11EdgeS004G001082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082E0AtanReduced * ((q11EdgeS004G001082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-59781148792591262729) (50904808816320365050916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082E0AtanRatio = N3.frac (-59781148792591262729) (50904808816320365050916) := rfl
  have hInt35 : (50904808816320365050916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50904808816320365050916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-59781148792591262729 : Int) * 50904808816320365050916 = (-59781148792591262729 : Int) * 50904808816320365050916 := rfl
  have hBridge38 : ((q11EdgeS004G001082E0AtanReduced - ((q11EdgeS004G001082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082E0AtanReduced * ((q11EdgeS004G001082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082E0AtanDown_exact : rdn q11EdgeS004G001082E0AtanRatio = q11EdgeS004G001082E0AtanDown := by
  have hBridge1 : q11EdgeS004G001082E0AtanRatio = N3.frac (-59781148792591262729) (50904808816320365050916) := rfl
  have hInt2 : 0 < (50904808816320365050916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-1291234950 : Int) * 50904808816320365050916 ≤ (-59781148792591262729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47439709458303198753496 rfl
  have hInt4 : (-59781148792591262729 : Int) * 1099511627776 < ((-1291234950 : Int)+1) * 50904808816320365050916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3465099358017166297419 rfl
  have hBridge5 : (rdn q11EdgeS004G001082E0AtanRatio) = N3.frac (-1291234950) 1099511627776 := root129_rdn_cert (-1291234950 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082E0AtanDown = N3.frac (-645617475) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-1291234950 : Int) * 549755813888 = (-645617475 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082E0AtanRatio) = q11EdgeS004G001082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082E0AtanUp_exact : rup q11EdgeS004G001082E0AtanRatio = q11EdgeS004G001082E0AtanUp := by
  have hBridge1 : q11EdgeS004G001082E0AtanRatio = N3.frac (-59781148792591262729) (50904808816320365050916) := rfl
  have hInt2 : 0 < (50904808816320365050916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-1291234949 : Int)-1) * 50904808816320365050916 < (-59781148792591262729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47439709458303198753495 rfl
  have hInt4 : (-59781148792591262729 : Int) * 1099511627776 ≤ (-1291234949 : Int) * 50904808816320365050916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3465099358017166297420 rfl
  have hBridge5 : (rup q11EdgeS004G001082E0AtanRatio) = N3.frac (-1291234949) 1099511627776 := root129_rup_cert (-1291234949 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082E0AtanUp = N3.frac (-1291234949) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-1291234949 : Int) * 1099511627776 = (-1291234949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082E0AtanRatio) = q11EdgeS004G001082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082E0AtanH0 : Rat := ((194172997271427470240911199968127941284655896536417248060728372822021332925195689533801952937006342312364569705749339873 : Rat) / (77 * 2 ^ 390))
def q11EdgeS004G001082E0AtanH1 : Rat := ((642464319016119377860994483281561823607300529540240203275170686424017668858006805071957396926517 : Rat) / (231 * 2 ^ 312))
def q11EdgeS004G001082E0AtanH2 : Rat := ((2125735780737124641291807984361025689874636949477855889595362508023086293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G001082E0AtanH3 : Rat := ((1004781297865586038469976564650295030689019087671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G001082E0AtanH4 : Rat := ((3324542252542914002061359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G001082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082E0AtanP1 : Rat := ((416821924025375625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G001082E0AtanP2 : Rat := ((173740516348216009671048922344140625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G001082E0AtanP3 : Rat := ((72418856305425625308847917790020196249121533447265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G001082E0AtanP4 : Rat := ((30185767020944714520672449449857880143286802123763724963745269775390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G001082E0AtanP5 : Rat := ((12582089487851906908398288374891141952957250414845474118936965466960506725406646728515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G001082E0AtanP6 : Rat := ((5244490748585884849187638363971383395831855641685699512505723964849386679626477880242085516452789306640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G001082E0AtanH6_exact : hsum (-q11EdgeS004G001082E0AtanDown ^ 2) 6 0 = q11EdgeS004G001082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G001082E0AtanDown = N3.frac (-645617475) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-645617475 : Int) * (-645617475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (416821924025375625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E0AtanDown ^ 2) = (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) := pow_two q11EdgeS004G001082E0AtanDown
  have hBridge8 : (q11EdgeS004G001082E0AtanDown ^ 2) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082E0AtanDown ^ 2)) = N3.frac (-416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082E0AtanH5_exact : hsum (-q11EdgeS004G001082E0AtanDown ^ 2) 5 1 = q11EdgeS004G001082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G001082E0AtanDown = N3.frac (-645617475) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-645617475 : Int) * (-645617475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (416821924025375625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E0AtanDown ^ 2) = (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) := pow_two q11EdgeS004G001082E0AtanDown
  have hBridge8 : (q11EdgeS004G001082E0AtanDown ^ 2) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082E0AtanDown ^ 2)) = N3.frac (-416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-416821924025375625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH6)) = q11EdgeS004G001082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082E0AtanDown ^ 2) 5 0 q11EdgeS004G001082E0AtanH6 q11EdgeS004G001082E0AtanH5 q11EdgeS004G001082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3ca058d446628d2b : q11EdgeS004G001082E0AtanH4 = N3.frac (3324542252542914002061359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E0AtanH4_exact : hsum (-q11EdgeS004G001082E0AtanDown ^ 2) 4 2 = q11EdgeS004G001082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G001082E0AtanDown = N3.frac (-645617475) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-645617475 : Int) * (-645617475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (416821924025375625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E0AtanDown ^ 2) = (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) := pow_two q11EdgeS004G001082E0AtanDown
  have hBridge8 : (q11EdgeS004G001082E0AtanDown ^ 2) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082E0AtanDown ^ 2)) = N3.frac (-416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082E0AtanH4 = N3.frac (3324542252542914002061359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3ca058d446628d2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-416821924025375625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-416821924025375625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH5) = N3.frac (-416821924025375625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-416821924025375625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324542252542914002061359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH5)) = N3.frac (3324542252542914002061359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324542252542914002061359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324542252542914002061359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH5)) = q11EdgeS004G001082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082E0AtanDown ^ 2) 4 1 q11EdgeS004G001082E0AtanH5 q11EdgeS004G001082E0AtanH4 q11EdgeS004G001082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2005c896004d8e3e : q11EdgeS004G001082E0AtanH3 = N3.frac (1004781297865586038469976564650295030689019087671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E0AtanH3_exact : hsum (-q11EdgeS004G001082E0AtanDown ^ 2) 3 3 = q11EdgeS004G001082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G001082E0AtanDown = N3.frac (-645617475) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-645617475 : Int) * (-645617475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (416821924025375625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E0AtanDown ^ 2) = (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) := pow_two q11EdgeS004G001082E0AtanDown
  have hBridge8 : (q11EdgeS004G001082E0AtanDown ^ 2) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082E0AtanDown ^ 2)) = N3.frac (-416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082E0AtanH3 = N3.frac (1004781297865586038469976564650295030689019087671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2005c896004d8e3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082E0AtanH4 = N3.frac (3324542252542914002061359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3ca058d446628d2b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-416821924025375625 : Int) * (3324542252542914002061359 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-153971344245399293822548878506474919219375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH4) = N3.frac (-153971344245399293822548878506474919219375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-153971344245399293822548878506474919219375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004781297865586038469976564650295030689019087671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH4)) = N3.frac (1004781297865586038469976564650295030689019087671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004781297865586038469976564650295030689019087671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004781297865586038469976564650295030689019087671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH4)) = q11EdgeS004G001082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082E0AtanDown ^ 2) 3 2 q11EdgeS004G001082E0AtanH4 q11EdgeS004G001082E0AtanH3 q11EdgeS004G001082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f90bb6a51ef7fdf9 : q11EdgeS004G001082E0AtanH2 = N3.frac (2125735780737124641291807984361025689874636949477855889595362508023086293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E0AtanH2_exact : hsum (-q11EdgeS004G001082E0AtanDown ^ 2) 2 4 = q11EdgeS004G001082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G001082E0AtanDown = N3.frac (-645617475) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-645617475 : Int) * (-645617475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (416821924025375625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E0AtanDown ^ 2) = (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) := pow_two q11EdgeS004G001082E0AtanDown
  have hBridge8 : (q11EdgeS004G001082E0AtanDown ^ 2) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082E0AtanDown ^ 2)) = N3.frac (-416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082E0AtanH2 = N3.frac (2125735780737124641291807984361025689874636949477855889595362508023086293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f90bb6a51ef7fdf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082E0AtanH3 = N3.frac (1004781297865586038469976564650295030689019087671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2005c896004d8e3e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-416821924025375625 : Int) * (1004781297865586038469976564650295030689019087671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-418814873801047619364244059629896060922790124633878938990581419375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH3) = N3.frac (-418814873801047619364244059629896060922790124633878938990581419375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-418814873801047619364244059629896060922790124633878938990581419375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125735780737124641291807984361025689874636949477855889595362508023086293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH3)) = N3.frac (2125735780737124641291807984361025689874636949477855889595362508023086293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125735780737124641291807984361025689874636949477855889595362508023086293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125735780737124641291807984361025689874636949477855889595362508023086293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH3)) = q11EdgeS004G001082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082E0AtanDown ^ 2) 2 3 q11EdgeS004G001082E0AtanH3 q11EdgeS004G001082E0AtanH2 q11EdgeS004G001082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_12b5c54fd8262d94 : q11EdgeS004G001082E0AtanH1 = N3.frac (642464319016119377860994483281561823607300529540240203275170686424017668858006805071957396926517) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E0AtanH1_exact : hsum (-q11EdgeS004G001082E0AtanDown ^ 2) 1 5 = q11EdgeS004G001082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G001082E0AtanDown = N3.frac (-645617475) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-645617475 : Int) * (-645617475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (416821924025375625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E0AtanDown ^ 2) = (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) := pow_two q11EdgeS004G001082E0AtanDown
  have hBridge8 : (q11EdgeS004G001082E0AtanDown ^ 2) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082E0AtanDown ^ 2)) = N3.frac (-416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082E0AtanH1 = N3.frac (642464319016119377860994483281561823607300529540240203275170686424017668858006805071957396926517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_12b5c54fd8262d94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082E0AtanH2 = N3.frac (2125735780737124641291807984361025689874636949477855889595362508023086293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f90bb6a51ef7fdf9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-416821924025375625 : Int) * (2125735780737124641291807984361025689874636949477855889595362508023086293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-177210655619286461046425749591121014730024948920895154307392919786012317161788212222761625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH2) = N3.frac (-177210655619286461046425749591121014730024948920895154307392919786012317161788212222761625) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-177210655619286461046425749591121014730024948920895154307392919786012317161788212222761625 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (642464319016119377860994483281561823607300529540240203275170686424017668858006805071957396926517 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH2)) = N3.frac (642464319016119377860994483281561823607300529540240203275170686424017668858006805071957396926517) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (642464319016119377860994483281561823607300529540240203275170686424017668858006805071957396926517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (642464319016119377860994483281561823607300529540240203275170686424017668858006805071957396926517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH2)) = q11EdgeS004G001082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082E0AtanDown ^ 2) 1 4 q11EdgeS004G001082E0AtanH2 q11EdgeS004G001082E0AtanH1 q11EdgeS004G001082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e83564c0a8610011 : q11EdgeS004G001082E0AtanH0 = N3.frac (194172997271427470240911199968127941284655896536417248060728372822021332925195689533801952937006342312364569705749339873) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E0AtanH0_exact : hsum (-q11EdgeS004G001082E0AtanDown ^ 2) 0 6 = q11EdgeS004G001082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G001082E0AtanDown = N3.frac (-645617475) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-645617475 : Int) * (-645617475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (416821924025375625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E0AtanDown ^ 2) = (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) := pow_two q11EdgeS004G001082E0AtanDown
  have hBridge8 : (q11EdgeS004G001082E0AtanDown ^ 2) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082E0AtanDown ^ 2)) = N3.frac (-416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082E0AtanH0 = N3.frac (194172997271427470240911199968127941284655896536417248060728372822021332925195689533801952937006342312364569705749339873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e83564c0a8610011
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082E0AtanH1 = N3.frac (642464319016119377860994483281561823607300529540240203275170686424017668858006805071957396926517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_12b5c54fd8262d94
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-416821924025375625 : Int) * (642464319016119377860994483281561823607300529540240203275170686424017668858006805071957396926517 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-89264404523317199909645379787546777058588436473118920817074101583964742564359247551167066521965530493030482649375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH1) = N3.frac (-89264404523317199909645379787546777058588436473118920817074101583964742564359247551167066521965530493030482649375) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-89264404523317199909645379787546777058588436473118920817074101583964742564359247551167066521965530493030482649375 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194172997271427470240911199968127941284655896536417248060728372822021332925195689533801952937006342312364569705749339873 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH1)) = N3.frac (194172997271427470240911199968127941284655896536417248060728372822021332925195689533801952937006342312364569705749339873) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194172997271427470240911199968127941284655896536417248060728372822021332925195689533801952937006342312364569705749339873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194172997271427470240911199968127941284655896536417248060728372822021332925195689533801952937006342312364569705749339873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082E0AtanDown ^ 2)) * q11EdgeS004G001082E0AtanH1)) = q11EdgeS004G001082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082E0AtanDown ^ 2) 0 5 q11EdgeS004G001082E0AtanH1 q11EdgeS004G001082E0AtanH0 q11EdgeS004G001082E0AtanH1_exact hBridge33
theorem q11EdgeS004G001082E0AtanP0_exact : (q11EdgeS004G001082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G001082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a647e6c682772495 : q11EdgeS004G001082E0AtanP1 = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E0AtanP1_exact : (q11EdgeS004G001082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G001082E0AtanP1 = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a647e6c682772495
  have hBridge2 : q11EdgeS004G001082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082E0AtanDown = N3.frac (-645617475) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-645617475 : Int) * (-645617475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (416821924025375625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E0AtanDown ^ 2) = (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) := pow_two q11EdgeS004G001082E0AtanDown
  have hBridge10 : (q11EdgeS004G001082E0AtanDown ^ 2) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (416821924025375625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (416821924025375625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082E0AtanP0 * (q11EdgeS004G001082E0AtanDown ^ 2)) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (416821924025375625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (416821924025375625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082E0AtanP0 * (q11EdgeS004G001082E0AtanDown ^ 2)) = q11EdgeS004G001082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E0AtanDown ^ 2) 0 q11EdgeS004G001082E0AtanP0 q11EdgeS004G001082E0AtanP1 q11EdgeS004G001082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6221f5a1a36500d4 : q11EdgeS004G001082E0AtanP2 = N3.frac (173740516348216009671048922344140625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E0AtanP2_exact : (q11EdgeS004G001082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G001082E0AtanP2 = N3.frac (173740516348216009671048922344140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6221f5a1a36500d4
  have hBridge2 : q11EdgeS004G001082E0AtanP1 = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a647e6c682772495
  have hBridge3 : q11EdgeS004G001082E0AtanDown = N3.frac (-645617475) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-645617475 : Int) * (-645617475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (416821924025375625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E0AtanDown ^ 2) = (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) := pow_two q11EdgeS004G001082E0AtanDown
  have hBridge10 : (q11EdgeS004G001082E0AtanDown ^ 2) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (416821924025375625 : Int) * (416821924025375625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (173740516348216009671048922344140625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082E0AtanP1 * (q11EdgeS004G001082E0AtanDown ^ 2)) = N3.frac (173740516348216009671048922344140625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173740516348216009671048922344140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (173740516348216009671048922344140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082E0AtanP1 * (q11EdgeS004G001082E0AtanDown ^ 2)) = q11EdgeS004G001082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E0AtanDown ^ 2) 1 q11EdgeS004G001082E0AtanP1 q11EdgeS004G001082E0AtanP2 q11EdgeS004G001082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4db5ff8073ca6f36 : q11EdgeS004G001082E0AtanP3 = N3.frac (72418856305425625308847917790020196249121533447265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E0AtanP3_exact : (q11EdgeS004G001082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G001082E0AtanP3 = N3.frac (72418856305425625308847917790020196249121533447265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4db5ff8073ca6f36
  have hBridge2 : q11EdgeS004G001082E0AtanP2 = N3.frac (173740516348216009671048922344140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6221f5a1a36500d4
  have hBridge3 : q11EdgeS004G001082E0AtanDown = N3.frac (-645617475) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-645617475 : Int) * (-645617475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (416821924025375625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E0AtanDown ^ 2) = (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) := pow_two q11EdgeS004G001082E0AtanDown
  have hBridge10 : (q11EdgeS004G001082E0AtanDown ^ 2) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (173740516348216009671048922344140625 : Int) * (416821924025375625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (72418856305425625308847917790020196249121533447265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082E0AtanP2 * (q11EdgeS004G001082E0AtanDown ^ 2)) = N3.frac (72418856305425625308847917790020196249121533447265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72418856305425625308847917790020196249121533447265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (72418856305425625308847917790020196249121533447265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082E0AtanP2 * (q11EdgeS004G001082E0AtanDown ^ 2)) = q11EdgeS004G001082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E0AtanDown ^ 2) 2 q11EdgeS004G001082E0AtanP2 q11EdgeS004G001082E0AtanP3 q11EdgeS004G001082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_152c0588536eed83 : q11EdgeS004G001082E0AtanP4 = N3.frac (30185767020944714520672449449857880143286802123763724963745269775390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E0AtanP4_exact : (q11EdgeS004G001082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G001082E0AtanP4 = N3.frac (30185767020944714520672449449857880143286802123763724963745269775390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_152c0588536eed83
  have hBridge2 : q11EdgeS004G001082E0AtanP3 = N3.frac (72418856305425625308847917790020196249121533447265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4db5ff8073ca6f36
  have hBridge3 : q11EdgeS004G001082E0AtanDown = N3.frac (-645617475) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-645617475 : Int) * (-645617475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (416821924025375625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E0AtanDown ^ 2) = (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) := pow_two q11EdgeS004G001082E0AtanDown
  have hBridge10 : (q11EdgeS004G001082E0AtanDown ^ 2) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72418856305425625308847917790020196249121533447265625 : Int) * (416821924025375625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (30185767020944714520672449449857880143286802123763724963745269775390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082E0AtanP3 * (q11EdgeS004G001082E0AtanDown ^ 2)) = N3.frac (30185767020944714520672449449857880143286802123763724963745269775390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30185767020944714520672449449857880143286802123763724963745269775390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (30185767020944714520672449449857880143286802123763724963745269775390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082E0AtanP3 * (q11EdgeS004G001082E0AtanDown ^ 2)) = q11EdgeS004G001082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E0AtanDown ^ 2) 3 q11EdgeS004G001082E0AtanP3 q11EdgeS004G001082E0AtanP4 q11EdgeS004G001082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4dfe88133232d25f : q11EdgeS004G001082E0AtanP5 = N3.frac (12582089487851906908398288374891141952957250414845474118936965466960506725406646728515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E0AtanP5_exact : (q11EdgeS004G001082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G001082E0AtanP5 = N3.frac (12582089487851906908398288374891141952957250414845474118936965466960506725406646728515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4dfe88133232d25f
  have hBridge2 : q11EdgeS004G001082E0AtanP4 = N3.frac (30185767020944714520672449449857880143286802123763724963745269775390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_152c0588536eed83
  have hBridge3 : q11EdgeS004G001082E0AtanDown = N3.frac (-645617475) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-645617475 : Int) * (-645617475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (416821924025375625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E0AtanDown ^ 2) = (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) := pow_two q11EdgeS004G001082E0AtanDown
  have hBridge10 : (q11EdgeS004G001082E0AtanDown ^ 2) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30185767020944714520672449449857880143286802123763724963745269775390625 : Int) * (416821924025375625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (12582089487851906908398288374891141952957250414845474118936965466960506725406646728515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082E0AtanP4 * (q11EdgeS004G001082E0AtanDown ^ 2)) = N3.frac (12582089487851906908398288374891141952957250414845474118936965466960506725406646728515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12582089487851906908398288374891141952957250414845474118936965466960506725406646728515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (12582089487851906908398288374891141952957250414845474118936965466960506725406646728515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082E0AtanP4 * (q11EdgeS004G001082E0AtanDown ^ 2)) = q11EdgeS004G001082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E0AtanDown ^ 2) 4 q11EdgeS004G001082E0AtanP4 q11EdgeS004G001082E0AtanP5 q11EdgeS004G001082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f7ca72128fd56666 : q11EdgeS004G001082E0AtanP6 = N3.frac (5244490748585884849187638363971383395831855641685699512505723964849386679626477880242085516452789306640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E0AtanP6_exact : (q11EdgeS004G001082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G001082E0AtanP6 = N3.frac (5244490748585884849187638363971383395831855641685699512505723964849386679626477880242085516452789306640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f7ca72128fd56666
  have hBridge2 : q11EdgeS004G001082E0AtanP5 = N3.frac (12582089487851906908398288374891141952957250414845474118936965466960506725406646728515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4dfe88133232d25f
  have hBridge3 : q11EdgeS004G001082E0AtanDown = N3.frac (-645617475) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-645617475 : Int) * (-645617475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (416821924025375625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E0AtanDown ^ 2) = (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanDown) := pow_two q11EdgeS004G001082E0AtanDown
  have hBridge10 : (q11EdgeS004G001082E0AtanDown ^ 2) = N3.frac (416821924025375625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12582089487851906908398288374891141952957250414845474118936965466960506725406646728515625 : Int) * (416821924025375625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5244490748585884849187638363971383395831855641685699512505723964849386679626477880242085516452789306640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082E0AtanP5 * (q11EdgeS004G001082E0AtanDown ^ 2)) = N3.frac (5244490748585884849187638363971383395831855641685699512505723964849386679626477880242085516452789306640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5244490748585884849187638363971383395831855641685699512505723964849386679626477880242085516452789306640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5244490748585884849187638363971383395831855641685699512505723964849386679626477880242085516452789306640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082E0AtanP5 * (q11EdgeS004G001082E0AtanDown ^ 2)) = q11EdgeS004G001082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E0AtanDown ^ 2) 5 q11EdgeS004G001082E0AtanP5 q11EdgeS004G001082E0AtanP6 q11EdgeS004G001082E0AtanP5_exact hBridge19
def q11EdgeS004G001082E0AtanSeries : QI := ⟨((-492546373191809199054047082128719319313558286537986385707930006149402212885495916082948129978182641111408956640592912634981637699331635891022685132417975 : Rat) / (1001 * 2 ^ 507)), ((-492546372810355305149468441550963114321548208395993927340300414558259747281750108737222148700523575359305000064152719449619513181604828198651460328756297 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS004G001082E0AtanShifted : QI := ⟨((48758834675835170261277689707852977402516451645508157288184705145335847972263222578412935423153487821702558716956074149898232425150477454280047018350365138555359175149533 : Rat) / (477313995361328125 * 2 ^ 507)), ((48758834676017061652432648730467833138311525162874683752035707559916171227944058359590727420781287498830526178234754516834067187077852695201501067507071035544358425163811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G001082E0AtanPositive : QI := ⟨((265387391702841674919466339820223877703287769730950274986676617834406435572521187579653602382005813080144582681328140101360230982677628199534606950866070025429558129362909 : Rat) / (477313995361328125 * 2 ^ 507)), ((265387391703023566311621257338475952070638996472964148481585011206045202387245228518138593455012360080709486593540118216497981507181812409901930895592365545967868248553507 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G001082E0AtanValue : QI := ⟨((1459043171869 : Rat) / 1099511627776), ((1459043171871 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_131dbd043ab34076 : q11EdgeS004G001082E0AtanSeries.lo = N3.frac (-492546373191809199054047082128719319313558286537986385707930006149402212885495916082948129978182641111408956640592912634981637699331635891022685132417975) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3e84369ef496080 : q11EdgeS004G001082E0AtanSeries.hi = N3.frac (-492546372810355305149468441550963114321548208395993927340300414558259747281750108737222148700523575359305000064152719449619513181604828198651460328756297) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E0AtanSeries_exact : atser q11EdgeS004G001082E0AtanRatio = q11EdgeS004G001082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082E0AtanRatio q11EdgeS004G001082E0AtanDown q11EdgeS004G001082E0AtanUp q11EdgeS004G001082E0AtanH0 q11EdgeS004G001082E0AtanP6 q11EdgeS004G001082E0AtanSeries
    q11EdgeS004G001082E0AtanDown_exact q11EdgeS004G001082E0AtanUp_exact q11EdgeS004G001082E0AtanH0_exact q11EdgeS004G001082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082E0AtanDown = N3.frac (-645617475) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G001082E0AtanUp = N3.frac (-1291234949) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G001082E0AtanH0 = N3.frac (194172997271427470240911199968127941284655896536417248060728372822021332925195689533801952937006342312364569705749339873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e83564c0a8610011
  have hBridge7 : q11EdgeS004G001082E0AtanP6 = N3.frac (5244490748585884849187638363971383395831855641685699512505723964849386679626477880242085516452789306640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f7ca72128fd56666
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-645617475 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645617474 rfl
  have hBridge11 : q11EdgeS004G001082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-645617475 : Int) * (194172997271427470240911199968127941284655896536417248060728372822021332925195689533801952937006342312364569705749339873 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-125361480211560892982574730622642841929147796165702949239416098722212037359299204957697144005258868782694474772887381791723080675 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanH0) = N3.frac (-125361480211560892982574730622642841929147796165702949239416098722212037359299204957697144005258868782694474772887381791723080675) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G001082E0AtanDown) = N3.frac (645617475) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-645617475) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (645617475 : Int) * (5244490748585884849187638363971383395831855641685699512505723964849386679626477880242085516452789306640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3385934874762878796973278881760335520273888163949626062872676429233049783399080592185247639866320788860321044921875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G001082E0AtanDown) * q11EdgeS004G001082E0AtanP6) = N3.frac (3385934874762878796973278881760335520273888163949626062872676429233049783399080592185247639866320788860321044921875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3385934874762878796973278881760335520273888163949626062872676429233049783399080592185247639866320788860321044921875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3385934874762878796973278881760335520273888163949626062872676429233049783399080592185247639866320788860321044921875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G001082E0AtanDown) * q11EdgeS004G001082E0AtanP6) / (13 : Rat)) = N3.frac (3385934874762878796973278881760335520273888163949626062872676429233049783399080592185247639866320788860321044921875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-125361480211560892982574730622642841929147796165702949239416098722212037359299204957697144005258868782694474772887381791723080675 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3385934874762878796973278881760335520273888163949626062872676429233049783399080592185247639866320788860321044921875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-492546373191809199054047082128719319313558286537986385707930006149402212885495916082948129978182641111408956640592912634981637699331635891022685132417975 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanH0) - (((-q11EdgeS004G001082E0AtanDown) * q11EdgeS004G001082E0AtanP6) / (13 : Rat))) = N3.frac (-492546373191809199054047082128719319313558286537986385707930006149402212885495916082948129978182641111408956640592912634981637699331635891022685132417975) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-125361480211560892982574730622642841929147796165702949239416098722212037359299204957697144005258868782694474772887381791723080675 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3385934874762878796973278881760335520273888163949626062872676429233049783399080592185247639866320788860321044921875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-492546373191809199054047082128719318792124315824503050974045058358310542763317138834705716295790471009519289997134501438453501159918234406533244214449225 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanH0) + (((-q11EdgeS004G001082E0AtanDown) * q11EdgeS004G001082E0AtanP6) / (13 : Rat))) = N3.frac (-492546373191809199054047082128719318792124315824503050974045058358310542763317138834705716295790471009519289997134501438453501159918234406533244214449225) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1291234949 : Int) * 549755813888 - (-645617475 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G001082E0AtanUp - q11EdgeS004G001082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-492546373191809199054047082128719318792124315824503050974045058358310542763317138834705716295790471009519289997134501438453501159918234406533244214449225 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-492546372810355305149468441550963114321548208395993927340300414558259747281750108737222148700523575359305000064152719449619513181604828198651460328756297 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanH0) + (((-q11EdgeS004G001082E0AtanDown) * q11EdgeS004G001082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G001082E0AtanUp - q11EdgeS004G001082E0AtanDown)) = N3.frac (-492546372810355305149468441550963114321548208395993927340300414558259747281750108737222148700523575359305000064152719449619513181604828198651460328756297) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G001082E0AtanSeries.lo = N3.frac (-492546373191809199054047082128719319313558286537986385707930006149402212885495916082948129978182641111408956640592912634981637699331635891022685132417975) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_131dbd043ab34076
  have hBridge53 : q11EdgeS004G001082E0AtanSeries.hi = N3.frac (-492546372810355305149468441550963114321548208395993927340300414558259747281750108737222148700523575359305000064152719449619513181604828198651460328756297) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3e84369ef496080
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-492546373191809199054047082128719319313558286537986385707930006149402212885495916082948129978182641111408956640592912634981637699331635891022685132417975 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-492546373191809199054047082128719319313558286537986385707930006149402212885495916082948129978182641111408956640592912634981637699331635891022685132417975 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanH0) - (((-q11EdgeS004G001082E0AtanDown) * q11EdgeS004G001082E0AtanP6) / (13 : Rat))) = q11EdgeS004G001082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-492546372810355305149468441550963114321548208395993927340300414558259747281750108737222148700523575359305000064152719449619513181604828198651460328756297 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-492546372810355305149468441550963114321548208395993927340300414558259747281750108737222148700523575359305000064152719449619513181604828198651460328756297 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G001082E0AtanDown * q11EdgeS004G001082E0AtanH0) + (((-q11EdgeS004G001082E0AtanDown) * q11EdgeS004G001082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G001082E0AtanUp - q11EdgeS004G001082E0AtanDown)) = q11EdgeS004G001082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4f467646ce32b14a : q11EdgeS004G001082E0AtanShifted.lo = N3.frac (48758834675835170261277689707852977402516451645508157288184705145335847972263222578412935423153487821702558716956074149898232425150477454280047018350365138555359175149533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7e4d752a6e67ace : q11EdgeS004G001082E0AtanShifted.hi = N3.frac (48758834676017061652432648730467833138311525162874683752035707559916171227944058359590727420781287498830526178234754516834067187077852695201501067507071035544358425163811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E0AtanShifted_exact : atanS q11EdgeS004G001082E0AtanReduced = q11EdgeS004G001082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082E0AtanReduced q11EdgeS004G001082E0AtanRatio q11EdgeS004G001082E0AtanIndex q11EdgeS004G001082E0AtanSeries q11EdgeS004G001082E0AtanShifted
    q11EdgeS004G001082E0AtanIndex_exact q11EdgeS004G001082E0AtanRatio_exact q11EdgeS004G001082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G001082E0AtanSeries.lo = N3.frac (-492546373191809199054047082128719319313558286537986385707930006149402212885495916082948129978182641111408956640592912634981637699331635891022685132417975) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_131dbd043ab34076
  have hBridge9 : q11EdgeS004G001082E0AtanSeries.hi = N3.frac (-492546372810355305149468441550963114321548208395993927340300414558259747281750108737222148700523575359305000064152719449619513181604828198651460328756297) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3e84369ef496080
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-492546373191809199054047082128719319313558286537986385707930006149402212885495916082948129978182641111408956640592912634981637699331635891022685132417975 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (48758834675835170261277689707852977402516451645508157288184705145335847972263222578412935423153487821702558716956074149898232425150477454280047018350365138555359175149533 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G001082E0AtanSeries.lo) = N3.frac (48758834675835170261277689707852977402516451645508157288184705145335847972263222578412935423153487821702558716956074149898232425150477454280047018350365138555359175149533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-492546372810355305149468441550963114321548208395993927340300414558259747281750108737222148700523575359305000064152719449619513181604828198651460328756297 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (48758834676017061652432648730467833138311525162874683752035707559916171227944058359590727420781287498830526178234754516834067187077852695201501067507071035544358425163811 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G001082E0AtanSeries.hi) = N3.frac (48758834676017061652432648730467833138311525162874683752035707559916171227944058359590727420781287498830526178234754516834067187077852695201501067507071035544358425163811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G001082E0AtanShifted.lo = N3.frac (48758834675835170261277689707852977402516451645508157288184705145335847972263222578412935423153487821702558716956074149898232425150477454280047018350365138555359175149533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f467646ce32b14a
  have hBridge21 : q11EdgeS004G001082E0AtanShifted.hi = N3.frac (48758834676017061652432648730467833138311525162874683752035707559916171227944058359590727420781287498830526178234754516834067187077852695201501067507071035544358425163811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7e4d752a6e67ace
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (48758834675835170261277689707852977402516451645508157288184705145335847972263222578412935423153487821702558716956074149898232425150477454280047018350365138555359175149533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (48758834675835170261277689707852977402516451645508157288184705145335847972263222578412935423153487821702558716956074149898232425150477454280047018350365138555359175149533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G001082E0AtanSeries.lo) = q11EdgeS004G001082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (48758834676017061652432648730467833138311525162874683752035707559916171227944058359590727420781287498830526178234754516834067187077852695201501067507071035544358425163811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (48758834676017061652432648730467833138311525162874683752035707559916171227944058359590727420781287498830526178234754516834067187077852695201501067507071035544358425163811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G001082E0AtanSeries.hi) = q11EdgeS004G001082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G001082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_11e989a46ddd3628 : q11EdgeS004G001082E0AtanPositive.lo = N3.frac (265387391702841674919466339820223877703287769730950274986676617834406435572521187579653602382005813080144582681328140101360230982677628199534606950866070025429558129362909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0351566044f8c9c : q11EdgeS004G001082E0AtanPositive.hi = N3.frac (265387391703023566311621257338475952070638996472964148481585011206045202387245228518138593455012360080709486593540118216497981507181812409901930895592365545967868248553507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E0AtanPositive_exact : atanP q11EdgeS004G001082E0AtanMagnitude = q11EdgeS004G001082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082E0AtanMagnitude q11EdgeS004G001082E0AtanReduced q11EdgeS004G001082E0AtanShifted q11EdgeS004G001082E0AtanPositive
    q11EdgeS004G001082E0AtanReduced_exact q11EdgeS004G001082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082E0AtanMagnitude = N3.frac (11981118612592591262729) (2980334365950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt7 : (1 : Int) * 2980334365950000000000 < (11981118612592591262729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9000784246642591262728 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G001082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G001082E0AtanShifted.lo = N3.frac (48758834675835170261277689707852977402516451645508157288184705145335847972263222578412935423153487821702558716956074149898232425150477454280047018350365138555359175149533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f467646ce32b14a
  have hBridge24 : q11EdgeS004G001082E0AtanShifted.hi = N3.frac (48758834676017061652432648730467833138311525162874683752035707559916171227944058359590727420781287498830526178234754516834067187077852695201501067507071035544358425163811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7e4d752a6e67ace
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (48758834676017061652432648730467833138311525162874683752035707559916171227944058359590727420781287498830526178234754516834067187077852695201501067507071035544358425163811 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (265387391702841674919466339820223877703287769730950274986676617834406435572521187579653602382005813080144582681328140101360230982677628199534606950866070025429558129362909 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082E0AtanShifted.hi) = N3.frac (265387391702841674919466339820223877703287769730950274986676617834406435572521187579653602382005813080144582681328140101360230982677628199534606950866070025429558129362909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (48758834675835170261277689707852977402516451645508157288184705145335847972263222578412935423153487821702558716956074149898232425150477454280047018350365138555359175149533 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (265387391703023566311621257338475952070638996472964148481585011206045202387245228518138593455012360080709486593540118216497981507181812409901930895592365545967868248553507 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082E0AtanShifted.lo) = N3.frac (265387391703023566311621257338475952070638996472964148481585011206045202387245228518138593455012360080709486593540118216497981507181812409901930895592365545967868248553507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G001082E0AtanPositive.lo = N3.frac (265387391702841674919466339820223877703287769730950274986676617834406435572521187579653602382005813080144582681328140101360230982677628199534606950866070025429558129362909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11e989a46ddd3628
  have hBridge46 : q11EdgeS004G001082E0AtanPositive.hi = N3.frac (265387391703023566311621257338475952070638996472964148481585011206045202387245228518138593455012360080709486593540118216497981507181812409901930895592365545967868248553507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0351566044f8c9c
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (265387391702841674919466339820223877703287769730950274986676617834406435572521187579653602382005813080144582681328140101360230982677628199534606950866070025429558129362909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (265387391702841674919466339820223877703287769730950274986676617834406435572521187579653602382005813080144582681328140101360230982677628199534606950866070025429558129362909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082E0AtanShifted.hi) = q11EdgeS004G001082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (265387391703023566311621257338475952070638996472964148481585011206045202387245228518138593455012360080709486593540118216497981507181812409901930895592365545967868248553507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (265387391703023566311621257338475952070638996472964148481585011206045202387245228518138593455012360080709486593540118216497981507181812409901930895592365545967868248553507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082E0AtanShifted.lo) = q11EdgeS004G001082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G001082E0AtanValue_exact : atanI q11EdgeS004G001082E0AtanArgument = q11EdgeS004G001082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082E0AtanArgument q11EdgeS004G001082E0AtanMagnitude q11EdgeS004G001082E0AtanPositive q11EdgeS004G001082E0AtanValue
    q11EdgeS004G001082E0AtanMagnitude_exact q11EdgeS004G001082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082E0AtanArgument = N3.frac (11981118612592591262729) (2980334365950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt7 : (0 : Int) * 2980334365950000000000 ≤ (11981118612592591262729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11981118612592591262729 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082E0AtanPositive.lo = N3.frac (265387391702841674919466339820223877703287769730950274986676617834406435572521187579653602382005813080144582681328140101360230982677628199534606950866070025429558129362909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11e989a46ddd3628
  have hBridge10 : q11EdgeS004G001082E0AtanPositive.hi = N3.frac (265387391703023566311621257338475952070638996472964148481585011206045202387245228518138593455012360080709486593540118216497981507181812409901930895592365545967868248553507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0351566044f8c9c
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1459043171869 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (265387391702841674919466339820223877703287769730950274986676617834406435572521187579653602382005813080144582681328140101360230982677628199534606950866070025429558129362909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42152372569977750247578748293537051399985538973378481707523641346537992089205620880996134700469310892264500282945252764460088317978155764069461639639172440225656428560384 rfl
  have hInt13 : (265387391702841674919466339820223877703287769730950274986676617834406435572521187579653602382005813080144582681328140101360230982677628199534606950866070025429558129362909 : Int) * 1099511627776 < ((1459043171869 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 157839326557465976063651896635932354811492652438310230101117390114901822986543843806391155486190238748118652232416541124713890795939768945792712195624827559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS004G001082E0AtanPositive.lo) = N3.frac (1459043171869) 1099511627776 := root129_rdn_cert (1459043171869 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1459043171871 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (265387391703023566311621257338475952070638996472964148481585011206045202387245228518138593455012360080709486593540118216497981507181812409901930895592365545967868248553507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42152374109230140792704581299020349810642602323359413954352023007619033527551374219866191409977653305104009907579884539879465667993796401317926381869771359772639003410431 rfl
  have hInt17 : (265387391703023566311621257338475952070638996472964148481585011206045202387245228518138593455012360080709486593540118216497981507181812409901930895592365545967868248553507 : Int) * 1099511627776 ≤ (1459043171871 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 157839325018213585518526063630449056400835589088329297854289008453820781548198090467521098776681896335279142607781909349294513445924128308544247453394228640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS004G001082E0AtanPositive.hi) = N3.frac (1459043171871) 1099511627776 := root129_rup_cert (1459043171871 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082E0AtanValue.lo = N3.frac (1459043171869) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G001082E0AtanValue.hi = N3.frac (1459043171871) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1459043171869 : Int) * 1099511627776 = (1459043171869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082E0AtanPositive.lo) = q11EdgeS004G001082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1459043171871 : Int) * 1099511627776 = (1459043171871 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082E0AtanPositive.hi) = q11EdgeS004G001082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082E0 : EV := ⟨⟨((415653087857 : Rat) / 1099511627776), ((415653091725 : Rat) / 1099511627776)⟩, ⟨((1843569728215 : Rat) / 2199023255552), ((460892432915 : Rat) / 549755813888)⟩, ⟨((1459043171869 : Rat) / 1099511627776), ((1459043171871 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G001082E0AtU_exact : edge q11EdgeS004G001082E0U q11EdgeS004G001082Y = q11EdgeS004G001082E0 := by
  refine q11Edge082_exact q11EdgeS004G001082E0U q11EdgeS004G001082Y q11EdgeS004G001082E0LogArgument q11EdgeS004G001082E0AtanArgument q11EdgeS004G001082E0LogValue q11EdgeS004G001082E0AtanValue q11EdgeS004G001082E0
    q11EdgeS004G001082E0LogArgument_exact q11EdgeS004G001082E0AtanArgument_exact q11EdgeS004G001082E0LogValue_exact q11EdgeS004G001082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082E0U = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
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
  have hInt18 : (0 : Int) * 5338757572619232605000 ≤ (11981118612592591262729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11981118612592591262729 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082E0LogValue.lo = N3.frac (1843569728215) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G001082E0LogValue.hi = N3.frac (460892432915) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1843569728215 : Int) * (2199023255552 : Int) = (1843569728215 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E0LogValue.lo) = N3.frac (1843569728215) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (460892432915 : Int) * (549755813888 : Int) = (460892432915 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E0LogValue.hi) = N3.frac (460892432915) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082E0AtanValue.lo = N3.frac (1459043171869) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G001082E0AtanValue.hi = N3.frac (1459043171871) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1843569728215 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-355453527337 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E0LogValue.lo) - (1 : Rat)) = N3.frac (-355453527337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11981118612592591262729 : Int) * (-355453527337 : Int) * (11740052057944037938735045672960000 : Int) = (-4258730872289020150850109950722673 : Int) * 5338757572619232605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E0LogValue.lo) - (1 : Rat))) = N3.frac (-4258730872289020150850109950722673) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (1459043171869 : Int) * (9171915670268779639636754432 : Int) = (6794432041446676549157109375 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082E0AtanValue.lo) = N3.frac (6794432041446676549157109375) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4258730872289020150850109950722673 : Int) * 9171915670268779639636754432 + (6794432041446676549157109375 : Int) * 11740052057944037938735045672960000) * (11740052057944037938735045672960000 : Int) = (4438142140762725832070990049277327 : Int) * 11740052057944037938735045672960000 * 9171915670268779639636754432 := rfl
  have hBridge57 : ((q11EdgeS004G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082E0AtanValue.lo)) = N3.frac (4438142140762725832070990049277327) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((460892432915 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-88863380973 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E0LogValue.hi) - (1 : Rat)) = N3.frac (-88863380973) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2935013014486009484683761418240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11981118612592591262729 : Int) * (-88863380973 : Int) * (2935013014486009484683761418240000 : Int) = (-1064682707753516632617158262655317 : Int) * 5338757572619232605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1064682707753516632617158262655317) (2935013014486009484683761418240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (1459043171871 : Int) * (9171915670268779639636754432 : Int) = (6794432041455990094050703125 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082E0AtanValue.hi) = N3.frac (6794432041455990094050703125) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2935013014486009484683761418240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2935013014486009484683761418240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1064682707753516632617158262655317 : Int) * 9171915670268779639636754432 + (6794432041455990094050703125 : Int) * 2935013014486009484683761418240000) * (2935013014486009484683761418240000 : Int) = (1109535545512400197479066737344683 : Int) * 2935013014486009484683761418240000 * 9171915670268779639636754432 := rfl
  have hBridge77 : ((q11EdgeS004G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082E0AtanValue.hi)) = N3.frac (1109535545512400197479066737344683) (2935013014486009484683761418240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11740052057944037938735045672960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (415653087857 : Int) * 11740052057944037938735045672960000 ≤ (4438142140762725832070990049277327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4919145668799171721061692973514752 rfl
  have hInt80 : (4438142140762725832070990049277327 : Int) * 1099511627776 < ((415653087857 : Int)+1) * 11740052057944037938735045672960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6820906389144866217673352699445247 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082E0AtanValue.lo))) = N3.frac (415653087857) 1099511627776 := root129_rdn_cert (415653087857 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2935013014486009484683761418240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((415653091725 : Int)-1) * 2935013014486009484683761418240000 < (1109535545512400197479066737344683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384232070959062154146806662955007 rfl
  have hInt84 : (1109535545512400197479066737344683 : Int) * 1099511627776 ≤ (415653091725 : Int) * 2935013014486009484683761418240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2550780943526947330536954755284992 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082E0AtanValue.hi))) = N3.frac (415653091725) 1099511627776 := root129_rup_cert (415653091725 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082E0.g.lo = N3.frac (415653087857) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (415653087857 : Int) * 1099511627776 = (415653087857 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082E0AtanValue.lo))) = q11EdgeS004G001082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082E0.g.hi = N3.frac (415653091725) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (415653091725 : Int) * 1099511627776 = (415653091725 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082E0AtanValue.hi))) = q11EdgeS004G001082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082E0.l.lo = N3.frac (1843569728215) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1843569728215 : Int) * 2199023255552 = (1843569728215 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E0LogValue.lo) = q11EdgeS004G001082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082E0.l.hi = N3.frac (460892432915) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (460892432915 : Int) * 549755813888 = (460892432915 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E0LogValue.hi) = q11EdgeS004G001082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082E0.a.lo = N3.frac (1459043171869) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1459043171869 : Int) * 1099511627776 = (1459043171869 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G001082E0AtanValue.lo = q11EdgeS004G001082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082E0.a.hi = N3.frac (1459043171871) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1459043171871 : Int) * 1099511627776 = (1459043171871 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G001082E0AtanValue.hi = q11EdgeS004G001082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082E0_exact : edge (q11EdgeS004G001082X) q11EdgeS004G001082Y = q11EdgeS004G001082E0 := by
  rw [q11EdgeS004G001082E0U_exact]
  exact q11EdgeS004G001082E0AtU_exact

end Li2Lean.P0.Q11Data
end
