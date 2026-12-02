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
def q11EdgeS004G001082F02U : Rat := ((25328012544140672775229 : Rat) / 5338757572619232605000)
def q11EdgeS004G001082F02LogArgument : Rat := ((650390612369009864086621097774842628756002441 : Rat) / 28502332419199200701929519139095086025000000)
def q11EdgeS004G001082F02AtanArgument : Rat := ((25328012544140672775229 : Rat) / 2980334365950000000000)
theorem q11EdgeS004G001082F02U_exact : q11EdgeS004G001082X + frequencyEdge 2 = q11EdgeS004G001082F02U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11981118612592591262729 : Int) * 2 + (5 : Int) * 5338757572619232605000) * (5338757572619232605000 : Int) = (25328012544140672775229 : Int) * 5338757572619232605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G001082X + frequencyEdge 2) = N3.frac (25328012544140672775229) (5338757572619232605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082F02U = N3.frac (25328012544140672775229) (5338757572619232605000) := rfl
  have hInt9 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25328012544140672775229 : Int) * 5338757572619232605000 = (25328012544140672775229 : Int) * 5338757572619232605000 := rfl
  have hBridge12 : (q11EdgeS004G001082X + frequencyEdge 2) = q11EdgeS004G001082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G001082F02LogArgument_exact : q11EdgeS004G001082F02U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082F02LogArgument := by
  have hBridge1 : q11EdgeS004G001082F02U = N3.frac (25328012544140672775229) (5338757572619232605000) := rfl
  have hInt2 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25328012544140672775229 : Int) * (25328012544140672775229 : Int) * (28502332419199200701929519139095086025000000 : Int) = (641508219436147275567218597774842628756002441 : Int) * 5338757572619232605000 * 5338757572619232605000 := rfl
  have hBridge6 : (q11EdgeS004G001082F02U * q11EdgeS004G001082F02U) = N3.frac (641508219436147275567218597774842628756002441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F02U ^ 2) = (q11EdgeS004G001082F02U * q11EdgeS004G001082F02U) := pow_two q11EdgeS004G001082F02U
  have hBridge8 : (q11EdgeS004G001082F02U ^ 2) = N3.frac (641508219436147275567218597774842628756002441) (28502332419199200701929519139095086025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((641508219436147275567218597774842628756002441 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 28502332419199200701929519139095086025000000) * (28502332419199200701929519139095086025000000 : Int) = (650390612369009864086621097774842628756002441 : Int) * 28502332419199200701929519139095086025000000 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082F02U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (650390612369009864086621097774842628756002441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082F02LogArgument = N3.frac (650390612369009864086621097774842628756002441) (28502332419199200701929519139095086025000000) := rfl
  have hInt23 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (650390612369009864086621097774842628756002441 : Int) * 28502332419199200701929519139095086025000000 = (650390612369009864086621097774842628756002441 : Int) * 28502332419199200701929519139095086025000000 := rfl
  have hBridge26 : ((q11EdgeS004G001082F02U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082F02AtanArgument_exact : q11EdgeS004G001082F02U / q11EdgeS004G001082Y = q11EdgeS004G001082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G001082F02U = N3.frac (25328012544140672775229) (5338757572619232605000) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25328012544140672775229 : Int) * 1067751514523846521 * (2980334365950000000000 : Int) = (25328012544140672775229 : Int) * 5338757572619232605000 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082F02U / q11EdgeS004G001082Y) = N3.frac (25328012544140672775229) (2980334365950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082F02AtanArgument = N3.frac (25328012544140672775229) (2980334365950000000000) := rfl
  have hInt10 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25328012544140672775229 : Int) * 2980334365950000000000 = (25328012544140672775229 : Int) * 2980334365950000000000 := rfl
  have hBridge13 : (q11EdgeS004G001082F02U / q11EdgeS004G001082Y) = q11EdgeS004G001082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082F02LogK : Int := 5
def q11EdgeS004G001082F02LogDown : Rat := ((784049913857 : Rat) / 1099511627776)
def q11EdgeS004G001082F02LogUp : Rat := ((392024956929 : Rat) / 549755813888)
def q11EdgeS004G001082F02LogY : Rat := ((-315461713919 : Rat) / 1883561541633)
theorem q11EdgeS004G001082F02LogK_exact : logRed q11EdgeS004G001082F02LogArgument = q11EdgeS004G001082F02LogK := by
  have hBridge1 : q11EdgeS004G001082F02LogArgument = N3.frac (650390612369009864086621097774842628756002441) (28502332419199200701929519139095086025000000) := rfl
  have hInt2 : (28502332419199200701929519139095086025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10986537546615619611459692237950387774727161 : Int) * 650390612369009864086621097774842628756002441 + (-250700215605695775945862757336720326419492873 : Int) * 28502332419199200701929519139095086025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082F02LogArgument.num = (650390612369009864086621097774842628756002441 : Int) ∧ q11EdgeS004G001082F02LogArgument.den = (28502332419199200701929519139095086025000000 : Nat) := N3.canonical hInt2 (10986537546615619611459692237950387774727161) (-250700215605695775945862757336720326419492873) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 650390612369009864086621097774842628756002441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (650390612369009864086621097774842628756002441 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 650390612369009864086621097774842628756002441 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28502332419199200701929519139095086025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28502332419199200701929519139095086025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28502332419199200701929519139095086025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (456037318707187211230872306225521376400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (650390612369009864086621097774842628756002441 : Int) * 1 * (456037318707187211230872306225521376400000000 : Int) = (650390612369009864086621097774842628756002441 : Int) * 28502332419199200701929519139095086025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G001082F02LogArgument / pow2z (4 : Int)) = N3.frac (650390612369009864086621097774842628756002441) (456037318707187211230872306225521376400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (456037318707187211230872306225521376400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456037318707187211230872306225521376399999999 rfl
  have hInt41 : (4 : Int) * 456037318707187211230872306225521376400000000 < (650390612369009864086621097774842628756002441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127022562278280747336374068422442380668007322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G001082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G001082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 650390612369009864086621097774842628756002441 : Int) - (Nat.log2 28502332419199200701929519139095086025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G001082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G001082F02LogDown_exact : rdn (q11EdgeS004G001082F02LogArgument / pow2z q11EdgeS004G001082F02LogK) = q11EdgeS004G001082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G001082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G001082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F02LogArgument = N3.frac (650390612369009864086621097774842628756002441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (912074637414374422461744612451042752800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (650390612369009864086621097774842628756002441 : Int) * 1 * (912074637414374422461744612451042752800000000 : Int) = (650390612369009864086621097774842628756002441 : Int) * 28502332419199200701929519139095086025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F02LogArgument / pow2z q11EdgeS004G001082F02LogK) = N3.frac (650390612369009864086621097774842628756002441) (912074637414374422461744612451042752800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (912074637414374422461744612451042752800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (784049913857 : Int) * 912074637414374422461744612451042752800000000 ≤ (650390612369009864086621097774842628756002441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184700094606297407987350323082964284939401216 rfl
  have hInt18 : (650390612369009864086621097774842628756002441 : Int) * 1099511627776 < ((784049913857 : Int)+1) * 912074637414374422461744612451042752800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 727374542808077014474394289368078467860598783 rfl
  have hBridge19 : (rdn (q11EdgeS004G001082F02LogArgument / pow2z q11EdgeS004G001082F02LogK)) = N3.frac (784049913857) 1099511627776 := root129_rdn_cert (784049913857 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082F02LogDown = N3.frac (784049913857) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (784049913857 : Int) * 1099511627776 = (784049913857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G001082F02LogArgument / pow2z q11EdgeS004G001082F02LogK)) = q11EdgeS004G001082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082F02LogUp_exact : rup (q11EdgeS004G001082F02LogArgument / pow2z q11EdgeS004G001082F02LogK) = q11EdgeS004G001082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G001082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G001082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F02LogArgument = N3.frac (650390612369009864086621097774842628756002441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (912074637414374422461744612451042752800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (650390612369009864086621097774842628756002441 : Int) * 1 * (912074637414374422461744612451042752800000000 : Int) = (650390612369009864086621097774842628756002441 : Int) * 28502332419199200701929519139095086025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F02LogArgument / pow2z q11EdgeS004G001082F02LogK) = N3.frac (650390612369009864086621097774842628756002441) (912074637414374422461744612451042752800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (912074637414374422461744612451042752800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((784049913858 : Int)-1) * 912074637414374422461744612451042752800000000 < (650390612369009864086621097774842628756002441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184700094606297407987350323082964284939401215 rfl
  have hInt18 : (650390612369009864086621097774842628756002441 : Int) * 1099511627776 ≤ (784049913858 : Int) * 912074637414374422461744612451042752800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 727374542808077014474394289368078467860598784 rfl
  have hBridge19 : (rup (q11EdgeS004G001082F02LogArgument / pow2z q11EdgeS004G001082F02LogK)) = N3.frac (784049913858) 1099511627776 := root129_rup_cert (784049913858 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082F02LogUp = N3.frac (392024956929) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (784049913858 : Int) * 549755813888 = (392024956929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G001082F02LogArgument / pow2z q11EdgeS004G001082F02LogK)) = q11EdgeS004G001082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082F02LogY_exact : logCoordinate q11EdgeS004G001082F02LogDown = q11EdgeS004G001082F02LogY := by
  have hBridge1 : q11EdgeS004G001082F02LogDown = N3.frac (784049913857) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((784049913857 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-315461713919 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082F02LogDown - (1 : Rat)) = N3.frac (-315461713919) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((784049913857 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1883561541633 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082F02LogDown + (1 : Rat)) = N3.frac (1883561541633) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-315461713919 : Int) * 1099511627776 * (1883561541633 : Int) = (-315461713919 : Int) * 1099511627776 * (1883561541633 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082F02LogDown - (1 : Rat)) / (q11EdgeS004G001082F02LogDown + (1 : Rat))) = N3.frac (-315461713919) (1883561541633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082F02LogDown = ((q11EdgeS004G001082F02LogDown - (1 : Rat)) / (q11EdgeS004G001082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082F02LogDown = N3.frac (-315461713919) (1883561541633) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082F02LogY = N3.frac (-315461713919) (1883561541633) := rfl
  have hInt23 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-315461713919 : Int) * 1883561541633 = (-315461713919 : Int) * 1883561541633 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082F02LogDown = q11EdgeS004G001082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082F02LogH0 : Rat := ((19859900736576556678630094072870110710205942471888502473277910637257545421793903673685701436629201614070008072480731634917028 : Rat) / 19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715)
def q11EdgeS004G001082F02LogH1 : Rat := ((1880099701552629497962244677300062758304746016376993916267201990095118666033252376172955079380360833 : Rat) / 5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435)
def q11EdgeS004G001082F02LogH2 : Rat := ((318994105351109455960681973645918629412856955946004640586707236209327442208 : Rat) / 1562956644943732147460687191522969498324022798537654997718262429973013626915)
def q11EdgeS004G001082F02LogH3 : Rat := ((12867821017979044370613484606863386756053405512965 : Rat) / 88108396586026641642393493288807527307914838999047)
def q11EdgeS004G001082F02LogH4 : Rat := ((403247370998445823236572 : Rat) / 3547804081118883592306689)
def q11EdgeS004G001082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082F02LogP1 : Rat := ((99516092948712998338561 : Rat) / 3547804081118883592306689)
def q11EdgeS004G001082F02LogP2 : Rat := ((9903452755776884948568520463766446746379550721 : Rat) / 12586913798003805948913356184115361043987834142721)
def q11EdgeS004G001082F02LogP3 : Rat := ((985552924957080371852533357882159183602330957768023519313978629652481 : Rat) / 44655904141249489927448205472084842809257794243932999934807497999228960769)
def q11EdgeS004G001082F02LogP4 : Rat := ((98078376485904776794041444809635702100170174974232281298115427130305606992248866481811619841 : Rat) / 158430398958378595105784026605907663773762971529631972449326918249527090877334427129531332997283841)
def q11EdgeS004G001082F02LogP5 : Rat := ((9760376830630167098796232229728923794453620171874213283757329221084262784970507674189262977729964187540017142988801 : Rat) / 562080015997828503818101162805287186259263799945007557190949581567097911356970707067785540881633325280349185247240855912449)
def q11EdgeS004G001082F02LogP6 : Rat := ((971314567891456494880545933521984388295738755036173955560088742774455868431322154760033489808472014937730221480208989279727821082829455361 : Rat) / 1994149774672463344449606461831682894648762198314130432657591078156332284093765647271591048803807171140806804808865663649489953218686425495741071361)
theorem q11EdgeS004G001082F02LogH6_exact : hsum (q11EdgeS004G001082F02LogY ^ 2) 6 0 = q11EdgeS004G001082F02LogH6 := by
  have hBridge1 : q11EdgeS004G001082F02LogY = N3.frac (-315461713919) (1883561541633) := rfl
  have hInt2 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315461713919 : Int) * (-315461713919 : Int) * (3547804081118883592306689 : Int) = (99516092948712998338561 : Int) * 1883561541633 * 1883561541633 := rfl
  have hBridge6 : (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) = N3.frac (99516092948712998338561) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F02LogY ^ 2) = (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) := pow_two q11EdgeS004G001082F02LogY
  have hBridge8 : (q11EdgeS004G001082F02LogY ^ 2) = N3.frac (99516092948712998338561) (3547804081118883592306689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082F02LogH5_exact : hsum (q11EdgeS004G001082F02LogY ^ 2) 5 1 = q11EdgeS004G001082F02LogH5 := by
  have hBridge1 : q11EdgeS004G001082F02LogY = N3.frac (-315461713919) (1883561541633) := rfl
  have hInt2 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315461713919 : Int) * (-315461713919 : Int) * (3547804081118883592306689 : Int) = (99516092948712998338561 : Int) * 1883561541633 * 1883561541633 := rfl
  have hBridge6 : (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) = N3.frac (99516092948712998338561) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F02LogY ^ 2) = (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) := pow_two q11EdgeS004G001082F02LogY
  have hBridge8 : (q11EdgeS004G001082F02LogY ^ 2) = N3.frac (99516092948712998338561) (3547804081118883592306689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99516092948712998338561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3547804081118883592306689 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH6)) = q11EdgeS004G001082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F02LogY ^ 2) 5 0 q11EdgeS004G001082F02LogH6 q11EdgeS004G001082F02LogH5 q11EdgeS004G001082F02LogH6_exact hBridge32
theorem q11EdgeS004G001082F02LogH4_exact : hsum (q11EdgeS004G001082F02LogY ^ 2) 4 2 = q11EdgeS004G001082F02LogH4 := by
  have hBridge1 : q11EdgeS004G001082F02LogY = N3.frac (-315461713919) (1883561541633) := rfl
  have hInt2 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315461713919 : Int) * (-315461713919 : Int) * (3547804081118883592306689 : Int) = (99516092948712998338561 : Int) * 1883561541633 * 1883561541633 := rfl
  have hBridge6 : (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) = N3.frac (99516092948712998338561) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F02LogY ^ 2) = (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) := pow_two q11EdgeS004G001082F02LogY
  have hBridge8 : (q11EdgeS004G001082F02LogY ^ 2) = N3.frac (99516092948712998338561) (3547804081118883592306689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F02LogH4 = N3.frac (403247370998445823236572) (3547804081118883592306689) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99516092948712998338561 : Int) * (1 : Int) * (3547804081118883592306689 : Int) = (9046917540792090758051 : Int) * 3547804081118883592306689 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH5) = N3.frac (9046917540792090758051) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3547804081118883592306689 + (9046917540792090758051 : Int) * 9) * (3547804081118883592306689 : Int) = (403247370998445823236572 : Int) * 9 * 3547804081118883592306689 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH5)) = N3.frac (403247370998445823236572) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (403247370998445823236572 : Int) * 3547804081118883592306689 = (403247370998445823236572 : Int) * 3547804081118883592306689 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH5)) = q11EdgeS004G001082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F02LogY ^ 2) 4 1 q11EdgeS004G001082F02LogH5 q11EdgeS004G001082F02LogH4 q11EdgeS004G001082F02LogH5_exact hBridge32
theorem q11EdgeS004G001082F02LogH3_exact : hsum (q11EdgeS004G001082F02LogY ^ 2) 3 3 = q11EdgeS004G001082F02LogH3 := by
  have hBridge1 : q11EdgeS004G001082F02LogY = N3.frac (-315461713919) (1883561541633) := rfl
  have hInt2 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315461713919 : Int) * (-315461713919 : Int) * (3547804081118883592306689 : Int) = (99516092948712998338561 : Int) * 1883561541633 * 1883561541633 := rfl
  have hBridge6 : (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) = N3.frac (99516092948712998338561) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F02LogY ^ 2) = (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) := pow_two q11EdgeS004G001082F02LogY
  have hBridge8 : (q11EdgeS004G001082F02LogY ^ 2) = N3.frac (99516092948712998338561) (3547804081118883592306689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F02LogH3 = N3.frac (12867821017979044370613484606863386756053405512965) (88108396586026641642393493288807527307914838999047) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F02LogH4 = N3.frac (403247370998445823236572) (3547804081118883592306689) := rfl
  have hInt19 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12586913798003805948913356184115361043987834142721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99516092948712998338561 : Int) * (403247370998445823236572 : Int) * (12586913798003805948913356184115361043987834142721 : Int) = (40129602853605488814304060392575101723653052892 : Int) * 3547804081118883592306689 * 3547804081118883592306689 := rfl
  have hBridge23 : ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH4) = N3.frac (40129602853605488814304060392575101723653052892) (12586913798003805948913356184115361043987834142721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12586913798003805948913356184115361043987834142721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88108396586026641642393493288807527307914838999047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12586913798003805948913356184115361043987834142721 + (40129602853605488814304060392575101723653052892 : Int) * 7) * (88108396586026641642393493288807527307914838999047 : Int) = (12867821017979044370613484606863386756053405512965 : Int) * 7 * 12586913798003805948913356184115361043987834142721 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH4)) = N3.frac (12867821017979044370613484606863386756053405512965) (88108396586026641642393493288807527307914838999047) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88108396586026641642393493288807527307914838999047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88108396586026641642393493288807527307914838999047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12867821017979044370613484606863386756053405512965 : Int) * 88108396586026641642393493288807527307914838999047 = (12867821017979044370613484606863386756053405512965 : Int) * 88108396586026641642393493288807527307914838999047 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH4)) = q11EdgeS004G001082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F02LogY ^ 2) 3 2 q11EdgeS004G001082F02LogH4 q11EdgeS004G001082F02LogH3 q11EdgeS004G001082F02LogH4_exact hBridge32
theorem q11EdgeS004G001082F02LogH2_exact : hsum (q11EdgeS004G001082F02LogY ^ 2) 2 4 = q11EdgeS004G001082F02LogH2 := by
  have hBridge1 : q11EdgeS004G001082F02LogY = N3.frac (-315461713919) (1883561541633) := rfl
  have hInt2 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315461713919 : Int) * (-315461713919 : Int) * (3547804081118883592306689 : Int) = (99516092948712998338561 : Int) * 1883561541633 * 1883561541633 := rfl
  have hBridge6 : (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) = N3.frac (99516092948712998338561) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F02LogY ^ 2) = (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) := pow_two q11EdgeS004G001082F02LogY
  have hBridge8 : (q11EdgeS004G001082F02LogY ^ 2) = N3.frac (99516092948712998338561) (3547804081118883592306689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F02LogH2 = N3.frac (318994105351109455960681973645918629412856955946004640586707236209327442208) (1562956644943732147460687191522969498324022798537654997718262429973013626915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F02LogH3 = N3.frac (12867821017979044370613484606863386756053405512965) (88108396586026641642393493288807527307914838999047) := rfl
  have hInt19 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88108396586026641642393493288807527307914838999047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (312591328988746429492137438304593899664804559707530999543652485994602725383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99516092948712998338561 : Int) * (12867821017979044370613484606863386756053405512965 : Int) * (312591328988746429492137438304593899664804559707530999543652485994602725383 : Int) = (1280555272472605293708907068264945949610479247694728208610950042944943365 : Int) * 3547804081118883592306689 * 88108396586026641642393493288807527307914838999047 := rfl
  have hBridge23 : ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH3) = N3.frac (1280555272472605293708907068264945949610479247694728208610950042944943365) (312591328988746429492137438304593899664804559707530999543652485994602725383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (312591328988746429492137438304593899664804559707530999543652485994602725383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1562956644943732147460687191522969498324022798537654997718262429973013626915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 312591328988746429492137438304593899664804559707530999543652485994602725383 + (1280555272472605293708907068264945949610479247694728208610950042944943365 : Int) * 5) * (1562956644943732147460687191522969498324022798537654997718262429973013626915 : Int) = (318994105351109455960681973645918629412856955946004640586707236209327442208 : Int) * 5 * 312591328988746429492137438304593899664804559707530999543652485994602725383 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH3)) = N3.frac (318994105351109455960681973645918629412856955946004640586707236209327442208) (1562956644943732147460687191522969498324022798537654997718262429973013626915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1562956644943732147460687191522969498324022798537654997718262429973013626915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1562956644943732147460687191522969498324022798537654997718262429973013626915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (318994105351109455960681973645918629412856955946004640586707236209327442208 : Int) * 1562956644943732147460687191522969498324022798537654997718262429973013626915 = (318994105351109455960681973645918629412856955946004640586707236209327442208 : Int) * 1562956644943732147460687191522969498324022798537654997718262429973013626915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH3)) = q11EdgeS004G001082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F02LogY ^ 2) 2 3 q11EdgeS004G001082F02LogH3 q11EdgeS004G001082F02LogH2 q11EdgeS004G001082F02LogH3_exact hBridge32
theorem q11EdgeS004G001082F02LogH1_exact : hsum (q11EdgeS004G001082F02LogY ^ 2) 1 5 = q11EdgeS004G001082F02LogH1 := by
  have hBridge1 : q11EdgeS004G001082F02LogY = N3.frac (-315461713919) (1883561541633) := rfl
  have hInt2 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315461713919 : Int) * (-315461713919 : Int) * (3547804081118883592306689 : Int) = (99516092948712998338561 : Int) * 1883561541633 * 1883561541633 := rfl
  have hBridge6 : (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) = N3.frac (99516092948712998338561) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F02LogY ^ 2) = (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) := pow_two q11EdgeS004G001082F02LogY
  have hBridge8 : (q11EdgeS004G001082F02LogY ^ 2) = N3.frac (99516092948712998338561) (3547804081118883592306689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F02LogH1 = N3.frac (1880099701552629497962244677300062758304746016376993916267201990095118666033252376172955079380360833) (5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F02LogH2 = N3.frac (318994105351109455960681973645918629412856955946004640586707236209327442208) (1562956644943732147460687191522969498324022798537654997718262429973013626915) := rfl
  have hInt19 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1562956644943732147460687191522969498324022798537654997718262429973013626915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99516092948712998338561 : Int) * (318994105351109455960681973645918629412856955946004640586707236209327442208 : Int) * (5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435 : Int) = (31745047038212555061431033564473347610844681864620904358387943850635939131017392995089527745382688 : Int) * 3547804081118883592306689 * 1562956644943732147460687191522969498324022798537654997718262429973013626915 := rfl
  have hBridge23 : ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH2) = N3.frac (31745047038212555061431033564473347610844681864620904358387943850635939131017392995089527745382688) (5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435 + (31745047038212555061431033564473347610844681864620904358387943850635939131017392995089527745382688 : Int) * 3) * (5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435 : Int) = (1880099701552629497962244677300062758304746016376993916267201990095118666033252376172955079380360833 : Int) * 3 * 5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH2)) = N3.frac (1880099701552629497962244677300062758304746016376993916267201990095118666033252376172955079380360833) (5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1880099701552629497962244677300062758304746016376993916267201990095118666033252376172955079380360833 : Int) * 5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435 = (1880099701552629497962244677300062758304746016376993916267201990095118666033252376172955079380360833 : Int) * 5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH2)) = q11EdgeS004G001082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F02LogY ^ 2) 1 4 q11EdgeS004G001082F02LogH2 q11EdgeS004G001082F02LogH1 q11EdgeS004G001082F02LogH2_exact hBridge32
theorem q11EdgeS004G001082F02LogH0_exact : hsum (q11EdgeS004G001082F02LogY ^ 2) 0 6 = q11EdgeS004G001082F02LogH0 := by
  have hBridge1 : q11EdgeS004G001082F02LogY = N3.frac (-315461713919) (1883561541633) := rfl
  have hInt2 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315461713919 : Int) * (-315461713919 : Int) * (3547804081118883592306689 : Int) = (99516092948712998338561 : Int) * 1883561541633 * 1883561541633 := rfl
  have hBridge6 : (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) = N3.frac (99516092948712998338561) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F02LogY ^ 2) = (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) := pow_two q11EdgeS004G001082F02LogY
  have hBridge8 : (q11EdgeS004G001082F02LogY ^ 2) = N3.frac (99516092948712998338561) (3547804081118883592306689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F02LogH0 = N3.frac (19859900736576556678630094072870110710205942471888502473277910637257545421793903673685701436629201614070008072480731634917028) (19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F02LogH1 = N3.frac (1880099701552629497962244677300062758304746016376993916267201990095118666033252376172955079380360833) (5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435) := rfl
  have hInt19 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99516092948712998338561 : Int) * (1880099701552629497962244677300062758304746016376993916267201990095118666033252376172955079380360833 : Int) * (19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715 : Int) = (187100176652559044996553374685059191131709473813237971594675282409118524299928926313207505772035229257786588827301677981313 : Int) * 3547804081118883592306689 * 5545063963543250828702440931206768232081704003537119035726442138733448180706704949533596654904934435 := rfl
  have hBridge23 : ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH1) = N3.frac (187100176652559044996553374685059191131709473813237971594675282409118524299928926313207505772035229257786588827301677981313) (19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715 + (187100176652559044996553374685059191131709473813237971594675282409118524299928926313207505772035229257786588827301677981313 : Int) * 1) * (19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715 : Int) = (19859900736576556678630094072870110710205942471888502473277910637257545421793903673685701436629201614070008072480731634917028 : Int) * 1 * 19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH1)) = N3.frac (19859900736576556678630094072870110710205942471888502473277910637257545421793903673685701436629201614070008072480731634917028) (19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19859900736576556678630094072870110710205942471888502473277910637257545421793903673685701436629201614070008072480731634917028 : Int) * 19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715 = (19859900736576556678630094072870110710205942471888502473277910637257545421793903673685701436629201614070008072480731634917028 : Int) * 19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082F02LogY ^ 2) * q11EdgeS004G001082F02LogH1)) = q11EdgeS004G001082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F02LogY ^ 2) 0 5 q11EdgeS004G001082F02LogH1 q11EdgeS004G001082F02LogH0 q11EdgeS004G001082F02LogH1_exact hBridge32
theorem q11EdgeS004G001082F02LogP0_exact : (q11EdgeS004G001082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082F02LogP0 := by
  have hBridge1 : q11EdgeS004G001082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082F02LogP1_exact : (q11EdgeS004G001082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082F02LogP1 := by
  have hBridge1 : q11EdgeS004G001082F02LogP1 = N3.frac (99516092948712998338561) (3547804081118883592306689) := rfl
  have hBridge2 : q11EdgeS004G001082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082F02LogY = N3.frac (-315461713919) (1883561541633) := rfl
  have hInt4 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315461713919 : Int) * (-315461713919 : Int) * (3547804081118883592306689 : Int) = (99516092948712998338561 : Int) * 1883561541633 * 1883561541633 := rfl
  have hBridge8 : (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) = N3.frac (99516092948712998338561) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F02LogY ^ 2) = (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) := pow_two q11EdgeS004G001082F02LogY
  have hBridge10 : (q11EdgeS004G001082F02LogY ^ 2) = N3.frac (99516092948712998338561) (3547804081118883592306689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (99516092948712998338561 : Int) * (3547804081118883592306689 : Int) = (99516092948712998338561 : Int) * 1 * 3547804081118883592306689 := rfl
  have hBridge15 : (q11EdgeS004G001082F02LogP0 * (q11EdgeS004G001082F02LogY ^ 2)) = N3.frac (99516092948712998338561) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99516092948712998338561 : Int) * 3547804081118883592306689 = (99516092948712998338561 : Int) * 3547804081118883592306689 := rfl
  have hBridge19 : (q11EdgeS004G001082F02LogP0 * (q11EdgeS004G001082F02LogY ^ 2)) = q11EdgeS004G001082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F02LogY ^ 2) 0 q11EdgeS004G001082F02LogP0 q11EdgeS004G001082F02LogP1 q11EdgeS004G001082F02LogP0_exact hBridge19
theorem q11EdgeS004G001082F02LogP2_exact : (q11EdgeS004G001082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082F02LogP2 := by
  have hBridge1 : q11EdgeS004G001082F02LogP2 = N3.frac (9903452755776884948568520463766446746379550721) (12586913798003805948913356184115361043987834142721) := rfl
  have hBridge2 : q11EdgeS004G001082F02LogP1 = N3.frac (99516092948712998338561) (3547804081118883592306689) := rfl
  have hBridge3 : q11EdgeS004G001082F02LogY = N3.frac (-315461713919) (1883561541633) := rfl
  have hInt4 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315461713919 : Int) * (-315461713919 : Int) * (3547804081118883592306689 : Int) = (99516092948712998338561 : Int) * 1883561541633 * 1883561541633 := rfl
  have hBridge8 : (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) = N3.frac (99516092948712998338561) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F02LogY ^ 2) = (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) := pow_two q11EdgeS004G001082F02LogY
  have hBridge10 : (q11EdgeS004G001082F02LogY ^ 2) = N3.frac (99516092948712998338561) (3547804081118883592306689) := hBridge9.trans hBridge8
  have hInt11 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12586913798003805948913356184115361043987834142721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99516092948712998338561 : Int) * (99516092948712998338561 : Int) * (12586913798003805948913356184115361043987834142721 : Int) = (9903452755776884948568520463766446746379550721 : Int) * 3547804081118883592306689 * 3547804081118883592306689 := rfl
  have hBridge15 : (q11EdgeS004G001082F02LogP1 * (q11EdgeS004G001082F02LogY ^ 2)) = N3.frac (9903452755776884948568520463766446746379550721) (12586913798003805948913356184115361043987834142721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12586913798003805948913356184115361043987834142721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12586913798003805948913356184115361043987834142721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9903452755776884948568520463766446746379550721 : Int) * 12586913798003805948913356184115361043987834142721 = (9903452755776884948568520463766446746379550721 : Int) * 12586913798003805948913356184115361043987834142721 := rfl
  have hBridge19 : (q11EdgeS004G001082F02LogP1 * (q11EdgeS004G001082F02LogY ^ 2)) = q11EdgeS004G001082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F02LogY ^ 2) 1 q11EdgeS004G001082F02LogP1 q11EdgeS004G001082F02LogP2 q11EdgeS004G001082F02LogP1_exact hBridge19
theorem q11EdgeS004G001082F02LogP3_exact : (q11EdgeS004G001082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082F02LogP3 := by
  have hBridge1 : q11EdgeS004G001082F02LogP3 = N3.frac (985552924957080371852533357882159183602330957768023519313978629652481) (44655904141249489927448205472084842809257794243932999934807497999228960769) := rfl
  have hBridge2 : q11EdgeS004G001082F02LogP2 = N3.frac (9903452755776884948568520463766446746379550721) (12586913798003805948913356184115361043987834142721) := rfl
  have hBridge3 : q11EdgeS004G001082F02LogY = N3.frac (-315461713919) (1883561541633) := rfl
  have hInt4 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315461713919 : Int) * (-315461713919 : Int) * (3547804081118883592306689 : Int) = (99516092948712998338561 : Int) * 1883561541633 * 1883561541633 := rfl
  have hBridge8 : (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) = N3.frac (99516092948712998338561) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F02LogY ^ 2) = (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) := pow_two q11EdgeS004G001082F02LogY
  have hBridge10 : (q11EdgeS004G001082F02LogY ^ 2) = N3.frac (99516092948712998338561) (3547804081118883592306689) := hBridge9.trans hBridge8
  have hInt11 : (12586913798003805948913356184115361043987834142721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44655904141249489927448205472084842809257794243932999934807497999228960769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9903452755776884948568520463766446746379550721 : Int) * (99516092948712998338561 : Int) * (44655904141249489927448205472084842809257794243932999934807497999228960769 : Int) = (985552924957080371852533357882159183602330957768023519313978629652481 : Int) * 12586913798003805948913356184115361043987834142721 * 3547804081118883592306689 := rfl
  have hBridge15 : (q11EdgeS004G001082F02LogP2 * (q11EdgeS004G001082F02LogY ^ 2)) = N3.frac (985552924957080371852533357882159183602330957768023519313978629652481) (44655904141249489927448205472084842809257794243932999934807497999228960769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44655904141249489927448205472084842809257794243932999934807497999228960769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44655904141249489927448205472084842809257794243932999934807497999228960769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (985552924957080371852533357882159183602330957768023519313978629652481 : Int) * 44655904141249489927448205472084842809257794243932999934807497999228960769 = (985552924957080371852533357882159183602330957768023519313978629652481 : Int) * 44655904141249489927448205472084842809257794243932999934807497999228960769 := rfl
  have hBridge19 : (q11EdgeS004G001082F02LogP2 * (q11EdgeS004G001082F02LogY ^ 2)) = q11EdgeS004G001082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F02LogY ^ 2) 2 q11EdgeS004G001082F02LogP2 q11EdgeS004G001082F02LogP3 q11EdgeS004G001082F02LogP2_exact hBridge19
theorem q11EdgeS004G001082F02LogP4_exact : (q11EdgeS004G001082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082F02LogP4 := by
  have hBridge1 : q11EdgeS004G001082F02LogP4 = N3.frac (98078376485904776794041444809635702100170174974232281298115427130305606992248866481811619841) (158430398958378595105784026605907663773762971529631972449326918249527090877334427129531332997283841) := rfl
  have hBridge2 : q11EdgeS004G001082F02LogP3 = N3.frac (985552924957080371852533357882159183602330957768023519313978629652481) (44655904141249489927448205472084842809257794243932999934807497999228960769) := rfl
  have hBridge3 : q11EdgeS004G001082F02LogY = N3.frac (-315461713919) (1883561541633) := rfl
  have hInt4 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315461713919 : Int) * (-315461713919 : Int) * (3547804081118883592306689 : Int) = (99516092948712998338561 : Int) * 1883561541633 * 1883561541633 := rfl
  have hBridge8 : (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) = N3.frac (99516092948712998338561) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F02LogY ^ 2) = (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) := pow_two q11EdgeS004G001082F02LogY
  have hBridge10 : (q11EdgeS004G001082F02LogY ^ 2) = N3.frac (99516092948712998338561) (3547804081118883592306689) := hBridge9.trans hBridge8
  have hInt11 : (44655904141249489927448205472084842809257794243932999934807497999228960769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (158430398958378595105784026605907663773762971529631972449326918249527090877334427129531332997283841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (985552924957080371852533357882159183602330957768023519313978629652481 : Int) * (99516092948712998338561 : Int) * (158430398958378595105784026605907663773762971529631972449326918249527090877334427129531332997283841 : Int) = (98078376485904776794041444809635702100170174974232281298115427130305606992248866481811619841 : Int) * 44655904141249489927448205472084842809257794243932999934807497999228960769 * 3547804081118883592306689 := rfl
  have hBridge15 : (q11EdgeS004G001082F02LogP3 * (q11EdgeS004G001082F02LogY ^ 2)) = N3.frac (98078376485904776794041444809635702100170174974232281298115427130305606992248866481811619841) (158430398958378595105784026605907663773762971529631972449326918249527090877334427129531332997283841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (158430398958378595105784026605907663773762971529631972449326918249527090877334427129531332997283841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (158430398958378595105784026605907663773762971529631972449326918249527090877334427129531332997283841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98078376485904776794041444809635702100170174974232281298115427130305606992248866481811619841 : Int) * 158430398958378595105784026605907663773762971529631972449326918249527090877334427129531332997283841 = (98078376485904776794041444809635702100170174974232281298115427130305606992248866481811619841 : Int) * 158430398958378595105784026605907663773762971529631972449326918249527090877334427129531332997283841 := rfl
  have hBridge19 : (q11EdgeS004G001082F02LogP3 * (q11EdgeS004G001082F02LogY ^ 2)) = q11EdgeS004G001082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F02LogY ^ 2) 3 q11EdgeS004G001082F02LogP3 q11EdgeS004G001082F02LogP4 q11EdgeS004G001082F02LogP3_exact hBridge19
theorem q11EdgeS004G001082F02LogP5_exact : (q11EdgeS004G001082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082F02LogP5 := by
  have hBridge1 : q11EdgeS004G001082F02LogP5 = N3.frac (9760376830630167098796232229728923794453620171874213283757329221084262784970507674189262977729964187540017142988801) (562080015997828503818101162805287186259263799945007557190949581567097911356970707067785540881633325280349185247240855912449) := rfl
  have hBridge2 : q11EdgeS004G001082F02LogP4 = N3.frac (98078376485904776794041444809635702100170174974232281298115427130305606992248866481811619841) (158430398958378595105784026605907663773762971529631972449326918249527090877334427129531332997283841) := rfl
  have hBridge3 : q11EdgeS004G001082F02LogY = N3.frac (-315461713919) (1883561541633) := rfl
  have hInt4 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315461713919 : Int) * (-315461713919 : Int) * (3547804081118883592306689 : Int) = (99516092948712998338561 : Int) * 1883561541633 * 1883561541633 := rfl
  have hBridge8 : (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) = N3.frac (99516092948712998338561) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F02LogY ^ 2) = (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) := pow_two q11EdgeS004G001082F02LogY
  have hBridge10 : (q11EdgeS004G001082F02LogY ^ 2) = N3.frac (99516092948712998338561) (3547804081118883592306689) := hBridge9.trans hBridge8
  have hInt11 : (158430398958378595105784026605907663773762971529631972449326918249527090877334427129531332997283841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (562080015997828503818101162805287186259263799945007557190949581567097911356970707067785540881633325280349185247240855912449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98078376485904776794041444809635702100170174974232281298115427130305606992248866481811619841 : Int) * (99516092948712998338561 : Int) * (562080015997828503818101162805287186259263799945007557190949581567097911356970707067785540881633325280349185247240855912449 : Int) = (9760376830630167098796232229728923794453620171874213283757329221084262784970507674189262977729964187540017142988801 : Int) * 158430398958378595105784026605907663773762971529631972449326918249527090877334427129531332997283841 * 3547804081118883592306689 := rfl
  have hBridge15 : (q11EdgeS004G001082F02LogP4 * (q11EdgeS004G001082F02LogY ^ 2)) = N3.frac (9760376830630167098796232229728923794453620171874213283757329221084262784970507674189262977729964187540017142988801) (562080015997828503818101162805287186259263799945007557190949581567097911356970707067785540881633325280349185247240855912449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (562080015997828503818101162805287186259263799945007557190949581567097911356970707067785540881633325280349185247240855912449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (562080015997828503818101162805287186259263799945007557190949581567097911356970707067785540881633325280349185247240855912449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9760376830630167098796232229728923794453620171874213283757329221084262784970507674189262977729964187540017142988801 : Int) * 562080015997828503818101162805287186259263799945007557190949581567097911356970707067785540881633325280349185247240855912449 = (9760376830630167098796232229728923794453620171874213283757329221084262784970507674189262977729964187540017142988801 : Int) * 562080015997828503818101162805287186259263799945007557190949581567097911356970707067785540881633325280349185247240855912449 := rfl
  have hBridge19 : (q11EdgeS004G001082F02LogP4 * (q11EdgeS004G001082F02LogY ^ 2)) = q11EdgeS004G001082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F02LogY ^ 2) 4 q11EdgeS004G001082F02LogP4 q11EdgeS004G001082F02LogP5 q11EdgeS004G001082F02LogP4_exact hBridge19
theorem q11EdgeS004G001082F02LogP6_exact : (q11EdgeS004G001082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082F02LogP6 := by
  have hBridge1 : q11EdgeS004G001082F02LogP6 = N3.frac (971314567891456494880545933521984388295738755036173955560088742774455868431322154760033489808472014937730221480208989279727821082829455361) (1994149774672463344449606461831682894648762198314130432657591078156332284093765647271591048803807171140806804808865663649489953218686425495741071361) := rfl
  have hBridge2 : q11EdgeS004G001082F02LogP5 = N3.frac (9760376830630167098796232229728923794453620171874213283757329221084262784970507674189262977729964187540017142988801) (562080015997828503818101162805287186259263799945007557190949581567097911356970707067785540881633325280349185247240855912449) := rfl
  have hBridge3 : q11EdgeS004G001082F02LogY = N3.frac (-315461713919) (1883561541633) := rfl
  have hInt4 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315461713919 : Int) * (-315461713919 : Int) * (3547804081118883592306689 : Int) = (99516092948712998338561 : Int) * 1883561541633 * 1883561541633 := rfl
  have hBridge8 : (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) = N3.frac (99516092948712998338561) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F02LogY ^ 2) = (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) := pow_two q11EdgeS004G001082F02LogY
  have hBridge10 : (q11EdgeS004G001082F02LogY ^ 2) = N3.frac (99516092948712998338561) (3547804081118883592306689) := hBridge9.trans hBridge8
  have hInt11 : (562080015997828503818101162805287186259263799945007557190949581567097911356970707067785540881633325280349185247240855912449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1994149774672463344449606461831682894648762198314130432657591078156332284093765647271591048803807171140806804808865663649489953218686425495741071361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9760376830630167098796232229728923794453620171874213283757329221084262784970507674189262977729964187540017142988801 : Int) * (99516092948712998338561 : Int) * (1994149774672463344449606461831682894648762198314130432657591078156332284093765647271591048803807171140806804808865663649489953218686425495741071361 : Int) = (971314567891456494880545933521984388295738755036173955560088742774455868431322154760033489808472014937730221480208989279727821082829455361 : Int) * 562080015997828503818101162805287186259263799945007557190949581567097911356970707067785540881633325280349185247240855912449 * 3547804081118883592306689 := rfl
  have hBridge15 : (q11EdgeS004G001082F02LogP5 * (q11EdgeS004G001082F02LogY ^ 2)) = N3.frac (971314567891456494880545933521984388295738755036173955560088742774455868431322154760033489808472014937730221480208989279727821082829455361) (1994149774672463344449606461831682894648762198314130432657591078156332284093765647271591048803807171140806804808865663649489953218686425495741071361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1994149774672463344449606461831682894648762198314130432657591078156332284093765647271591048803807171140806804808865663649489953218686425495741071361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1994149774672463344449606461831682894648762198314130432657591078156332284093765647271591048803807171140806804808865663649489953218686425495741071361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (971314567891456494880545933521984388295738755036173955560088742774455868431322154760033489808472014937730221480208989279727821082829455361 : Int) * 1994149774672463344449606461831682894648762198314130432657591078156332284093765647271591048803807171140806804808865663649489953218686425495741071361 = (971314567891456494880545933521984388295738755036173955560088742774455868431322154760033489808472014937730221480208989279727821082829455361 : Int) * 1994149774672463344449606461831682894648762198314130432657591078156332284093765647271591048803807171140806804808865663649489953218686425495741071361 := rfl
  have hBridge19 : (q11EdgeS004G001082F02LogP5 * (q11EdgeS004G001082F02LogY ^ 2)) = q11EdgeS004G001082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F02LogY ^ 2) 5 q11EdgeS004G001082F02LogP5 q11EdgeS004G001082F02LogP6 q11EdgeS004G001082F02LogP5_exact hBridge19
def q11EdgeS004G001082F02LogPositive : QI := ⟨((3438818494549 : Rat) / 1099511627776), ((429852311865 : Rat) / 137438953472)⟩
theorem q11EdgeS004G001082F02LogPositive_exact : logPos q11EdgeS004G001082F02LogArgument q11EdgeS004G001082F02LogK = q11EdgeS004G001082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082F02LogArgument q11EdgeS004G001082F02LogK q11EdgeS004G001082F02LogDown q11EdgeS004G001082F02LogUp q11EdgeS004G001082F02LogY q11EdgeS004G001082F02LogH0 q11EdgeS004G001082F02LogP6 q11EdgeS004G001082F02LogPositive
    q11EdgeS004G001082F02LogDown_exact q11EdgeS004G001082F02LogUp_exact q11EdgeS004G001082F02LogY_exact q11EdgeS004G001082F02LogH0_exact q11EdgeS004G001082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F02LogDown = N3.frac (784049913857) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082F02LogUp = N3.frac (392024956929) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G001082F02LogY = N3.frac (-315461713919) (1883561541633) := rfl
  have hBridge7 : q11EdgeS004G001082F02LogH0 = N3.frac (19859900736576556678630094072870110710205942471888502473277910637257545421793903673685701436629201614070008072480731634917028) (19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715) := rfl
  have hBridge8 : q11EdgeS004G001082F02LogP6 = N3.frac (971314567891456494880545933521984388295738755036173955560088742774455868431322154760033489808472014937730221480208989279727821082829455361) (1994149774672463344449606461831682894648762198314130432657591078156332284093765647271591048803807171140806804808865663649489953218686425495741071361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (784049913857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784049913856 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1883561541633 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1883561541632 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-315461713919 : Int) * 1 < (0 : Int) * 1883561541633 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315461713918 rfl
  have hBridge16 : q11EdgeS004G001082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G001082F02LogY) = N3.frac (315461713919) (1883561541633) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-315461713919) (1883561541633))
  have hInt18 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37054930550888990580119035848849682804382990810821684726554714308409472768088654339489706384505260424902893214969697038774020146077122595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-315461713919 : Int) * (19859900736576556678630094072870110710205942471888502473277910637257545421793903673685701436629201614070008072480731634917028 : Int) * (37054930550888990580119035848849682804382990810821684726554714308409472768088654339489706384505260424902893214969697038774020146077122595 : Int) = (-6265038324621651102396095557239808404108844937640662466890520187632586776574096628486481874922768507259125931798937179654008638237712732 : Int) * 1883561541633 * 19672800559923997633633540698185051519074232998075264501683235354848426897493974747372493930857166384812221483653429956935715 := rfl
  have hBridge22 : (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogH0) = N3.frac (-6265038324621651102396095557239808404108844937640662466890520187632586776574096628486481874922768507259125931798937179654008638237712732) (37054930550888990580119035848849682804382990810821684726554714308409472768088654339489706384505260424902893214969697038774020146077122595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37054930550888990580119035848849682804382990810821684726554714308409472768088654339489706384505260424902893214969697038774020146077122595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37054930550888990580119035848849682804382990810821684726554714308409472768088654339489706384505260424902893214969697038774020146077122595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6265038324621651102396095557239808404108844937640662466890520187632586776574096628486481874922768507259125931798937179654008638237712732 : Int) * (37054930550888990580119035848849682804382990810821684726554714308409472768088654339489706384505260424902893214969697038774020146077122595 : Int) = (-12530076649243302204792191114479616808217689875281324933781040375265173553148193256972963749845537014518251863597874359308017276475425464 : Int) * 1 * 37054930550888990580119035848849682804382990810821684726554714308409472768088654339489706384505260424902893214969697038774020146077122595 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogH0)) = N3.frac (-12530076649243302204792191114479616808217689875281324933781040375265173553148193256972963749845537014518251863597874359308017276475425464) (37054930550888990580119035848849682804382990810821684726554714308409472768088654339489706384505260424902893214969697038774020146077122595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1994149774672463344449606461831682894648762198314130432657591078156332284093765647271591048803807171140806804808865663649489953218686425495741071361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3756103823829164634705183841127843206007418452311777591344373540392247828408661346899094136129622375833638732581203927329632945238734053989968248648520225472513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (315461713919 : Int) * (971314567891456494880545933521984388295738755036173955560088742774455868431322154760033489808472014937730221480208989279727821082829455361 : Int) * (3756103823829164634705183841127843206007418452311777591344373540392247828408661346899094136129622375833638732581203927329632945238734053989968248648520225472513 : Int) = (306412558341531751832241269359251031197734551107982728865215334387367775507972452883836328856819400878803745727790196896493635760616762450158362869759 : Int) * 1883561541633 * 1994149774672463344449606461831682894648762198314130432657591078156332284093765647271591048803807171140806804808865663649489953218686425495741071361 := rfl
  have hBridge32 : ((-q11EdgeS004G001082F02LogY) * q11EdgeS004G001082F02LogP6) = N3.frac (306412558341531751832241269359251031197734551107982728865215334387367775507972452883836328856819400878803745727790196896493635760616762450158362869759) (3756103823829164634705183841127843206007418452311777591344373540392247828408661346899094136129622375833638732581203927329632945238734053989968248648520225472513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1883561541633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-315461713919 : Int) * (-315461713919 : Int) * (3547804081118883592306689 : Int) = (99516092948712998338561 : Int) * 1883561541633 * 1883561541633 := rfl
  have hBridge37 : (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) = N3.frac (99516092948712998338561) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G001082F02LogY ^ 2) = (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogY) := pow_two q11EdgeS004G001082F02LogY
  have hBridge39 : (q11EdgeS004G001082F02LogY ^ 2) = N3.frac (99516092948712998338561) (3547804081118883592306689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3547804081118883592306689 - (99516092948712998338561 : Int) * 1) * (3547804081118883592306689 : Int) = (3448287988170170593968128 : Int) * 1 * 3547804081118883592306689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G001082F02LogY ^ 2)) = N3.frac (3448287988170170593968128) (3547804081118883592306689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3756103823829164634705183841127843206007418452311777591344373540392247828408661346899094136129622375833638732581203927329632945238734053989968248648520225472513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3547804081118883592306689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3650744912031725385147489569608316338437157479812277088912413114552461340096308679990893497510957664206658839439147832950030912592241400627085543191605753675776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3448287988170170593968128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (306412558341531751832241269359251031197734551107982728865215334387367775507972452883836328856819400878803745727790196896493635760616762450158362869759 : Int) * 3547804081118883592306689 * (3650744912031725385147489569608316338437157479812277088912413114552461340096308679990893497510957664206658839439147832950030912592241400627085543191605753675776 : Int) = (306412558341531751832241269359251031197734551107982728865215334387367775507972452883836328856819400878803745727790196896493635760616762450158362869759 : Int) * 3756103823829164634705183841127843206007418452311777591344373540392247828408661346899094136129622375833638732581203927329632945238734053989968248648520225472513 * (3448287988170170593968128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G001082F02LogY) * q11EdgeS004G001082F02LogP6) / ((1 : Rat) - (q11EdgeS004G001082F02LogY ^ 2))) = N3.frac (306412558341531751832241269359251031197734551107982728865215334387367775507972452883836328856819400878803745727790196896493635760616762450158362869759) (3650744912031725385147489569608316338437157479812277088912413114552461340096308679990893497510957664206658839439147832950030912592241400627085543191605753675776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3650744912031725385147489569608316338437157479812277088912413114552461340096308679990893497510957664206658839439147832950030912592241400627085543191605753675776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1825372456015862692573744784804158169218578739906138544456206557276230670048154339995446748755478832103329419719573916475015456296120700313542771595802876837888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (306412558341531751832241269359251031197734551107982728865215334387367775507972452883836328856819400878803745727790196896493635760616762450158362869759 : Int) * (1825372456015862692573744784804158169218578739906138544456206557276230670048154339995446748755478832103329419719573916475015456296120700313542771595802876837888 : Int) = (306412558341531751832241269359251031197734551107982728865215334387367775507972452883836328856819400878803745727790196896493635760616762450158362869759 : Int) * 1 * 3650744912031725385147489569608316338437157479812277088912413114552461340096308679990893497510957664206658839439147832950030912592241400627085543191605753675776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G001082F02LogY) * q11EdgeS004G001082F02LogP6) / ((1 : Rat) - (q11EdgeS004G001082F02LogY ^ 2)))) = N3.frac (306412558341531751832241269359251031197734551107982728865215334387367775507972452883836328856819400878803745727790196896493635760616762450158362869759) (1825372456015862692573744784804158169218578739906138544456206557276230670048154339995446748755478832103329419719573916475015456296120700313542771595802876837888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G001082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G001082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G001082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G001082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((392024956929 : Int) * 1099511627776 - (784049913857 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G001082F02LogUp - q11EdgeS004G001082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (784049913857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (784049913857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (784049913857 : Int) = (1 : Int) * 1099511627776 * (784049913857 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G001082F02LogUp - q11EdgeS004G001082F02LogDown) / q11EdgeS004G001082F02LogDown) = N3.frac (1) (784049913857) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (37054930550888990580119035848849682804382990810821684726554714308409472768088654339489706384505260424902893214969697038774020146077122595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1825372456015862692573744784804158169218578739906138544456206557276230670048154339995446748755478832103329419719573916475015456296120700313542771595802876837888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9126862280079313462868723924020790846092893699530692722281032786381153350240771699977233743777394160516647098597869582375077281480603501567713857979014384189440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12530076649243302204792191114479616808217689875281324933781040375265173553148193256972963749845537014518251863597874359308017276475425464 : Int) * 1825372456015862692573744784804158169218578739906138544456206557276230670048154339995446748755478832103329419719573916475015456296120700313542771595802876837888 - (306412558341531751832241269359251031197734551107982728865215334387367775507972452883836328856819400878803745727790196896493635760616762450158362869759 : Int) * 37054930550888990580119035848849682804382990810821684726554714308409472768088654339489706384505260424902893214969697038774020146077122595) * (9126862280079313462868723924020790846092893699530692722281032786381153350240771699977233743777394160516647098597869582375077281480603501567713857979014384189440 : Int) = (-3086236630134721282286711076304542760457779539130665963422410195579896257391380489263743346164306416451104836492421957444548377341818741804565718177633304035323 : Int) * 37054930550888990580119035848849682804382990810821684726554714308409472768088654339489706384505260424902893214969697038774020146077122595 * 1825372456015862692573744784804158169218578739906138544456206557276230670048154339995446748755478832103329419719573916475015456296120700313542771595802876837888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F02LogY) * q11EdgeS004G001082F02LogP6) / ((1 : Rat) - (q11EdgeS004G001082F02LogY ^ 2))))) = N3.frac (-3086236630134721282286711076304542760457779539130665963422410195579896257391380489263743346164306416451104836492421957444548377341818741804565718177633304035323) (9126862280079313462868723924020790846092893699530692722281032786381153350240771699977233743777394160516647098597869582375077281480603501567713857979014384189440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G001082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9126862280079313462868723924020790846092893699530692722281032786381153350240771699977233743777394160516647098597869582375077281480603501567713857979014384189440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (174081082917772549874662855606475655481202959051717619367237716415045802120986398696465182185695536814053480121571914336682839994060583144525792274074828800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3086236630134721282286711076304542760457779539130665963422410195579896257391380489263743346164306416451104836492421957444548377341818741804565718177633304035323 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 9126862280079313462868723924020790846092893699530692722281032786381153350240771699977233743777394160516647098597869582375077281480603501567713857979014384189440) * (174081082917772549874662855606475655481202959051717619367237716415045802120986398696465182185695536814053480121571914336682839994060583144525792274074828800000000000000000000 : Int) = (544453766896147324570799424661598037942439985952364004070257431823507552336614961949174122377385260327866228459384325766175483191681672246629431499364360767046005766568154673 : Int) * 9126862280079313462868723924020790846092893699530692722281032786381153350240771699977233743777394160516647098597869582375077281480603501567713857979014384189440 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F02LogY) * q11EdgeS004G001082F02LogP6) / ((1 : Rat) - (q11EdgeS004G001082F02LogY ^ 2))))) + ((q11EdgeS004G001082F02LogK : Rat) * L2.lo)) = N3.frac (544453766896147324570799424661598037942439985952364004070257431823507552336614961949174122377385260327866228459384325766175483191681672246629431499364360767046005766568154673) (174081082917772549874662855606475655481202959051717619367237716415045802120986398696465182185695536814053480121571914336682839994060583144525792274074828800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (37054930550888990580119035848849682804382990810821684726554714308409472768088654339489706384505260424902893214969697038774020146077122595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1825372456015862692573744784804158169218578739906138544456206557276230670048154339995446748755478832103329419719573916475015456296120700313542771595802876837888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3042287426693104487622907974673596948697631233176897574093677595460384450080257233325744581259131386838882366199289860791692427160201167189237952659671461396480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12530076649243302204792191114479616808217689875281324933781040375265173553148193256972963749845537014518251863597874359308017276475425464 : Int) * 1825372456015862692573744784804158169218578739906138544456206557276230670048154339995446748755478832103329419719573916475015456296120700313542771595802876837888 + (306412558341531751832241269359251031197734551107982728865215334387367775507972452883836328856819400878803745727790196896493635760616762450158362869759 : Int) * 37054930550888990580119035848849682804382990810821684726554714308409472768088654339489706384505260424902893214969697038774020146077122595) * (3042287426693104487622907974673596948697631233176897574093677595460384450080257233325744581259131386838882366199289860791692427160201167189237952659671461396480 : Int) = (-1028745542356865232957131185994043355621756409051106817447527635642580971172567578061339605775314375960970275901461500055548802792294128066132697892016558445911 : Int) * 37054930550888990580119035848849682804382990810821684726554714308409472768088654339489706384505260424902893214969697038774020146077122595 * 1825372456015862692573744784804158169218578739906138544456206557276230670048154339995446748755478832103329419719573916475015456296120700313542771595802876837888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F02LogY) * q11EdgeS004G001082F02LogP6) / ((1 : Rat) - (q11EdgeS004G001082F02LogY ^ 2))))) = N3.frac (-1028745542356865232957131185994043355621756409051106817447527635642580971172567578061339605775314375960970275901461500055548802792294128066132697892016558445911) (3042287426693104487622907974673596948697631233176897574093677595460384450080257233325744581259131386838882366199289860791692427160201167189237952659671461396480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3042287426693104487622907974673596948697631233176897574093677595460384450080257233325744581259131386838882366199289860791692427160201167189237952659671461396480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (784049913857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (434612489527586355374701139239085278385375890453842510584811085065769207154322461903677797322733055262697480885612837255956061022885881027033993237095923056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1028745542356865232957131185994043355621756409051106817447527635642580971172567578061339605775314375960970275901461500055548802792294128066132697892016558445911 : Int) * 784049913857 + (1 : Int) * 3042287426693104487622907974673596948697631233176897574093677595460384450080257233325744581259131386838882366199289860791692427160201167189237952659671461396480) * (434612489527586355374701139239085278385375890453842510584811085065769207154322461903677797322733055262697480885612837255956061022885881027033993237095923056640 : Int) = (-146963648907569287333914868931984095542563671869377321964425937055745950284767260301432472921900832849063458752804435062010057031802344963485178959196069448753 : Int) * 3042287426693104487622907974673596948697631233176897574093677595460384450080257233325744581259131386838882366199289860791692427160201167189237952659671461396480 * 784049913857 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F02LogY) * q11EdgeS004G001082F02LogP6) / ((1 : Rat) - (q11EdgeS004G001082F02LogY ^ 2))))) + ((q11EdgeS004G001082F02LogUp - q11EdgeS004G001082F02LogDown) / q11EdgeS004G001082F02LogDown)) = N3.frac (-146963648907569287333914868931984095542563671869377321964425937055745950284767260301432472921900832849063458752804435062010057031802344963485178959196069448753) (434612489527586355374701139239085278385375890453842510584811085065769207154322461903677797322733055262697480885612837255956061022885881027033993237095923056640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G001082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (434612489527586355374701139239085278385375890453842510584811085065769207154322461903677797322733055262697480885612837255956061022885881027033993237095923056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8289575377036788089269659790784555022914426621510362827011319829287895339094590414117389627890263657812070481979614968413468571145742054501228203527372800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-146963648907569287333914868931984095542563671869377321964425937055745950284767260301432472921900832849063458752804435062010057031802344963485178959196069448753 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 434612489527586355374701139239085278385375890453842510584811085065769207154322461903677797322733055262697480885612837255956061022885881027033993237095923056640) * (8289575377036788089269659790784555022914426621510362827011319829287895339094590414117389627890263657812070481979614968413468571145742054501228203527372800000000000000000000 : Int) = (25926369854991090955078181326576654827531073057077633133841598899019511563408798675452121016052835665928333182610815802687310344448088603580418073232553628197306856813107027 : Int) * 434612489527586355374701139239085278385375890453842510584811085065769207154322461903677797322733055262697480885612837255956061022885881027033993237095923056640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F02LogY) * q11EdgeS004G001082F02LogP6) / ((1 : Rat) - (q11EdgeS004G001082F02LogY ^ 2))))) + ((q11EdgeS004G001082F02LogUp - q11EdgeS004G001082F02LogDown) / q11EdgeS004G001082F02LogDown)) + ((q11EdgeS004G001082F02LogK : Rat) * L2.hi)) = N3.frac (25926369854991090955078181326576654827531073057077633133841598899019511563408798675452121016052835665928333182610815802687310344448088603580418073232553628197306856813107027) (8289575377036788089269659790784555022914426621510362827011319829287895339094590414117389627890263657812070481979614968413468571145742054501228203527372800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (174081082917772549874662855606475655481202959051717619367237716415045802120986398696465182185695536814053480121571914336682839994060583144525792274074828800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3438818494549 : Int) * 174081082917772549874662855606475655481202959051717619367237716415045802120986398696465182185695536814053480121571914336682839994060583144525792274074828800000000000000000000 ≤ (544453766896147324570799424661598037942439985952364004070257431823507552336614961949174122377385260327866228459384325766175483191681672246629431499364360767046005766568154673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3567665561936211687958698011658933922643245455228396625742308888430374209247262406555284389916048117328767236190131291980644158019678900098640505557528278434425754770997248 rfl
  have hInt115 : (544453766896147324570799424661598037942439985952364004070257431823507552336614961949174122377385260327866228459384325766175483191681672246629431499364360767046005766568154673 : Int) * 1099511627776 < ((3438818494549 : Int)+1) * 174081082917772549874662855606475655481202959051717619367237716415045802120986398696465182185695536814053480121571914336682839994060583144525792274074828800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170513417355836338186704157594816721558559713596489222741495407526615427911739136289909897795779488696724712885381783044702195836040904244427151768517300521565574245229002751 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F02LogY) * q11EdgeS004G001082F02LogP6) / ((1 : Rat) - (q11EdgeS004G001082F02LogY ^ 2))))) + ((q11EdgeS004G001082F02LogK : Rat) * L2.lo))) = N3.frac (3438818494549) 1099511627776 := root129_rdn_cert (3438818494549 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8289575377036788089269659790784555022914426621510362827011319829287895339094590414117389627890263657812070481979614968413468571145742054501228203527372800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3438818494920 : Int)-1) * 8289575377036788089269659790784555022914426621510362827011319829287895339094590414117389627890263657812070481979614968413468571145742054501228203527372800000000000000000000 < (25926369854991090955078181326576654827531073057077633133841598899019511563408798675452121016052835665928333182610815802687310344448088603580418073232553628197306856813107027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4621922759844348049068868969848564693272997246855663275892343937608322917107581145294432414102708378606283397300914847690981599263817327580275018216751433945463068873981951 rfl
  have hInt119 : (25926369854991090955078181326576654827531073057077633133841598899019511563408798675452121016052835665928333182610815802687310344448088603580418073232553628197306856813107027 : Int) * 1099511627776 ≤ (3438818494920 : Int) * 8289575377036788089269659790784555022914426621510362827011319829287895339094590414117389627890263657812070481979614968413468571145742054501228203527372800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3667652617192440040200790820935990329641429374654699551118975891679572421987009268822957213787555279205787084678700120722486971881924726920953185310621366054536931126018048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F02LogY) * q11EdgeS004G001082F02LogP6) / ((1 : Rat) - (q11EdgeS004G001082F02LogY ^ 2))))) + ((q11EdgeS004G001082F02LogUp - q11EdgeS004G001082F02LogDown) / q11EdgeS004G001082F02LogDown)) + ((q11EdgeS004G001082F02LogK : Rat) * L2.hi))) = N3.frac (3438818494920) 1099511627776 := root129_rup_cert (3438818494920 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G001082F02LogPositive.lo = N3.frac (3438818494549) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G001082F02LogPositive.hi = N3.frac (429852311865) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3438818494549 : Int) * 1099511627776 = (3438818494549 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F02LogY) * q11EdgeS004G001082F02LogP6) / ((1 : Rat) - (q11EdgeS004G001082F02LogY ^ 2))))) + ((q11EdgeS004G001082F02LogK : Rat) * L2.lo))) = q11EdgeS004G001082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3438818494920 : Int) * 137438953472 = (429852311865 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G001082F02LogY * q11EdgeS004G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F02LogY) * q11EdgeS004G001082F02LogP6) / ((1 : Rat) - (q11EdgeS004G001082F02LogY ^ 2))))) + ((q11EdgeS004G001082F02LogUp - q11EdgeS004G001082F02LogDown) / q11EdgeS004G001082F02LogDown)) + ((q11EdgeS004G001082F02LogK : Rat) * L2.hi))) = q11EdgeS004G001082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G001082F02LogValue : QI := ⟨((3438818494549 : Rat) / 1099511627776), ((429852311865 : Rat) / 137438953472)⟩
theorem q11EdgeS004G001082F02LogValue_exact : logI q11EdgeS004G001082F02LogArgument = q11EdgeS004G001082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082F02LogArgument q11EdgeS004G001082F02LogK q11EdgeS004G001082F02LogPositive q11EdgeS004G001082F02LogValue q11EdgeS004G001082F02LogK_exact q11EdgeS004G001082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F02LogArgument = N3.frac (650390612369009864086621097774842628756002441) (28502332419199200701929519139095086025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt7 : (0 : Int) * 28502332419199200701929519139095086025000000 < (650390612369009864086621097774842628756002441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650390612369009864086621097774842628756002440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082F02LogPositive.lo = N3.frac (3438818494549) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G001082F02LogPositive.hi = N3.frac (429852311865) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G001082F02LogValue.lo = N3.frac (3438818494549) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G001082F02LogValue.hi = N3.frac (429852311865) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3438818494549 : Int) * 1099511627776 = (3438818494549 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G001082F02LogPositive.lo = q11EdgeS004G001082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (429852311865 : Int) * 137438953472 = (429852311865 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G001082F02LogPositive.hi = q11EdgeS004G001082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082F02AtanMagnitude : Rat := ((25328012544140672775229 : Rat) / 2980334365950000000000)
def q11EdgeS004G001082F02AtanReduced : Rat := ((2980334365950000000000 : Rat) / 25328012544140672775229)
def q11EdgeS004G001082F02AtanRatio : Rat := ((2980334365950000000000 : Rat) / 25328012544140672775229)
def q11EdgeS004G001082F02AtanDown : Rat := ((129378974537 : Rat) / 1099511627776)
def q11EdgeS004G001082F02AtanUp : Rat := ((64689487269 : Rat) / 549755813888)
def q11EdgeS004G001082F02AtanIndex : Nat := 0
theorem q11EdgeS004G001082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082F02AtanArgument = q11EdgeS004G001082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082F02AtanArgument = N3.frac (25328012544140672775229) (2980334365950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt5 : (0 : Int) * 2980334365950000000000 ≤ (25328012544140672775229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25328012544140672775229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082F02AtanMagnitude = N3.frac (25328012544140672775229) (2980334365950000000000) := rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25328012544140672775229 : Int) * 2980334365950000000000 = (25328012544140672775229 : Int) * 2980334365950000000000 := rfl
  have hBridge11 : q11EdgeS004G001082F02AtanArgument = q11EdgeS004G001082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082F02AtanMagnitude = q11EdgeS004G001082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G001082F02AtanMagnitude = N3.frac (25328012544140672775229) (2980334365950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt5 : (1 : Int) * 2980334365950000000000 < (25328012544140672775229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22347678178190672775228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G001082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25328012544140672775229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25328012544140672775229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2980334365950000000000 * (25328012544140672775229 : Int) = (2980334365950000000000 : Int) * 1 * (25328012544140672775229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G001082F02AtanMagnitude) = N3.frac (2980334365950000000000) (25328012544140672775229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G001082F02AtanReduced = N3.frac (2980334365950000000000) (25328012544140672775229) := rfl
  have hInt14 : (25328012544140672775229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (25328012544140672775229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2980334365950000000000 : Int) * 25328012544140672775229 = (2980334365950000000000 : Int) * 25328012544140672775229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G001082F02AtanMagnitude) = q11EdgeS004G001082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G001082F02AtanIndex_exact : atIdx q11EdgeS004G001082F02AtanReduced = q11EdgeS004G001082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G001082F02AtanReduced = N3.frac (2980334365950000000000) (25328012544140672775229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (25328012544140672775229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25328012544140672775228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2980334365950000000000 : Int) * 8 < (1 : Int) * 25328012544140672775229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485337616540672775228 rfl
  have hBridge13 : q11EdgeS004G001082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G001082F02AtanIndex]
theorem q11EdgeS004G001082F02AtanRatio_exact : (q11EdgeS004G001082F02AtanReduced - (q11EdgeS004G001082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082F02AtanReduced * ((q11EdgeS004G001082F02AtanIndex : Rat) / 4)) = q11EdgeS004G001082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G001082F02AtanReduced = N3.frac (2980334365950000000000) (25328012544140672775229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G001082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G001082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G001082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (25328012544140672775229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25328012544140672775229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2980334365950000000000 : Int) * 1 - (0 : Int) * 25328012544140672775229) * (25328012544140672775229 : Int) = (2980334365950000000000 : Int) * 25328012544140672775229 * 1 := rfl
  have hBridge16 : (q11EdgeS004G001082F02AtanReduced - ((q11EdgeS004G001082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2980334365950000000000) (25328012544140672775229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (25328012544140672775229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2980334365950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 25328012544140672775229 * 1 := rfl
  have hBridge22 : (q11EdgeS004G001082F02AtanReduced * ((q11EdgeS004G001082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082F02AtanReduced * ((q11EdgeS004G001082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (25328012544140672775229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25328012544140672775229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2980334365950000000000 : Int) * 1 * (25328012544140672775229 : Int) = (2980334365950000000000 : Int) * 25328012544140672775229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082F02AtanReduced - ((q11EdgeS004G001082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082F02AtanReduced * ((q11EdgeS004G001082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2980334365950000000000) (25328012544140672775229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082F02AtanRatio = N3.frac (2980334365950000000000) (25328012544140672775229) := rfl
  have hInt35 : (25328012544140672775229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (25328012544140672775229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2980334365950000000000 : Int) * 25328012544140672775229 = (2980334365950000000000 : Int) * 25328012544140672775229 := rfl
  have hBridge38 : ((q11EdgeS004G001082F02AtanReduced - ((q11EdgeS004G001082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082F02AtanReduced * ((q11EdgeS004G001082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082F02AtanDown_exact : rdn q11EdgeS004G001082F02AtanRatio = q11EdgeS004G001082F02AtanDown := by
  have hBridge1 : q11EdgeS004G001082F02AtanRatio = N3.frac (2980334365950000000000) (25328012544140672775229) := rfl
  have hInt2 : 0 < (25328012544140672775229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (129378974537 : Int) * 25328012544140672775229 ≤ (2980334365950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1244677094798084656027 rfl
  have hInt4 : (2980334365950000000000 : Int) * 1099511627776 < ((129378974537 : Int)+1) * 25328012544140672775229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24083335449342588119201 rfl
  have hBridge5 : (rdn q11EdgeS004G001082F02AtanRatio) = N3.frac (129378974537) 1099511627776 := root129_rdn_cert (129378974537 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082F02AtanDown = N3.frac (129378974537) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129378974537 : Int) * 1099511627776 = (129378974537 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082F02AtanRatio) = q11EdgeS004G001082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082F02AtanUp_exact : rup q11EdgeS004G001082F02AtanRatio = q11EdgeS004G001082F02AtanUp := by
  have hBridge1 : q11EdgeS004G001082F02AtanRatio = N3.frac (2980334365950000000000) (25328012544140672775229) := rfl
  have hInt2 : 0 < (25328012544140672775229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((129378974538 : Int)-1) * 25328012544140672775229 < (2980334365950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1244677094798084656026 rfl
  have hInt4 : (2980334365950000000000 : Int) * 1099511627776 ≤ (129378974538 : Int) * 25328012544140672775229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24083335449342588119202 rfl
  have hBridge5 : (rup q11EdgeS004G001082F02AtanRatio) = N3.frac (129378974538) 1099511627776 := root129_rup_cert (129378974538 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082F02AtanUp = N3.frac (64689487269) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129378974538 : Int) * 549755813888 = (64689487269 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082F02AtanRatio) = q11EdgeS004G001082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082F02AtanH0 : Rat := ((8906539542272759193256265398451770296831017856257698863693713827291081978250850201608885235106646153561869942283788889934613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G001082F02AtanH1 : Rat := ((2446770019649767782194993149156247801180684148240928250890631888467592505657977091978744894363167483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G001082F02AtanH2 : Rat := ((1212444290789528829241784733061347869957722457394798070508563743274297089013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G001082F02AtanH3 : Rat := ((143148133574182932382996591542305730012935622642079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G001082F02AtanH4 : Rat := ((13147533744290709672488615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G001082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082F02AtanP1 : Rat := ((16738919052245694364369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G001082F02AtanP2 : Rat := ((280191411037633894857470933837058686936768161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G001082F02AtanP3 : Rat := ((4690101348493454542267229709476109217347961077773382389012012055409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G001082F02AtanP4 : Rat := ((78507226819260309204497159728729412364706839788242853574816127411034874744127479463321921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G001082F02AtanP5 : Rat := ((1314126114743890533482299542379865242080171730365071483517135028985902287701213422252087971218385872629319032849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G001082F02AtanP6 : Rat := ((21997050659140120731972011458563257620025859257036466075417284599610682394478862290492288686177704890614125776204169873677148886157281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G001082F02AtanH6_exact : hsum (-q11EdgeS004G001082F02AtanDown ^ 2) 6 0 = q11EdgeS004G001082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G001082F02AtanDown = N3.frac (129378974537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129378974537 : Int) * (129378974537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16738919052245694364369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F02AtanDown ^ 2) = (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) := pow_two q11EdgeS004G001082F02AtanDown
  have hBridge8 : (q11EdgeS004G001082F02AtanDown ^ 2) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F02AtanDown ^ 2)) = N3.frac (-16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082F02AtanH5_exact : hsum (-q11EdgeS004G001082F02AtanDown ^ 2) 5 1 = q11EdgeS004G001082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G001082F02AtanDown = N3.frac (129378974537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129378974537 : Int) * (129378974537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16738919052245694364369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F02AtanDown ^ 2) = (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) := pow_two q11EdgeS004G001082F02AtanDown
  have hBridge8 : (q11EdgeS004G001082F02AtanDown ^ 2) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F02AtanDown ^ 2)) = N3.frac (-16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16738919052245694364369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH6)) = q11EdgeS004G001082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F02AtanDown ^ 2) 5 0 q11EdgeS004G001082F02AtanH6 q11EdgeS004G001082F02AtanH5 q11EdgeS004G001082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fc9c7bcef358aa21 : q11EdgeS004G001082F02AtanH4 = N3.frac (13147533744290709672488615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F02AtanH4_exact : hsum (-q11EdgeS004G001082F02AtanDown ^ 2) 4 2 = q11EdgeS004G001082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G001082F02AtanDown = N3.frac (129378974537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129378974537 : Int) * (129378974537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16738919052245694364369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F02AtanDown ^ 2) = (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) := pow_two q11EdgeS004G001082F02AtanDown
  have hBridge8 : (q11EdgeS004G001082F02AtanDown ^ 2) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F02AtanDown ^ 2)) = N3.frac (-16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F02AtanH4 = N3.frac (13147533744290709672488615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc9c7bcef358aa21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16738919052245694364369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16738919052245694364369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH5) = N3.frac (-16738919052245694364369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16738919052245694364369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13147533744290709672488615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH5)) = N3.frac (13147533744290709672488615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13147533744290709672488615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13147533744290709672488615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH5)) = q11EdgeS004G001082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F02AtanDown ^ 2) 4 1 q11EdgeS004G001082F02AtanH5 q11EdgeS004G001082F02AtanH4 q11EdgeS004G001082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2789c5bdc041a5d3 : q11EdgeS004G001082F02AtanH3 = N3.frac (143148133574182932382996591542305730012935622642079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F02AtanH3_exact : hsum (-q11EdgeS004G001082F02AtanDown ^ 2) 3 3 = q11EdgeS004G001082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G001082F02AtanDown = N3.frac (129378974537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129378974537 : Int) * (129378974537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16738919052245694364369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F02AtanDown ^ 2) = (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) := pow_two q11EdgeS004G001082F02AtanDown
  have hBridge8 : (q11EdgeS004G001082F02AtanDown ^ 2) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F02AtanDown ^ 2)) = N3.frac (-16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F02AtanH3 = N3.frac (143148133574182932382996591542305730012935622642079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2789c5bdc041a5d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F02AtanH4 = N3.frac (13147533744290709672488615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc9c7bcef358aa21
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16738919052245694364369 : Int) * (13147533744290709672488615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-220075503082350931309743842372326990428814158935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH4) = N3.frac (-220075503082350931309743842372326990428814158935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-220075503082350931309743842372326990428814158935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143148133574182932382996591542305730012935622642079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH4)) = N3.frac (143148133574182932382996591542305730012935622642079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143148133574182932382996591542305730012935622642079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143148133574182932382996591542305730012935622642079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH4)) = q11EdgeS004G001082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F02AtanDown ^ 2) 3 2 q11EdgeS004G001082F02AtanH4 q11EdgeS004G001082F02AtanH3 q11EdgeS004G001082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b5df8ae04a194c15 : q11EdgeS004G001082F02AtanH2 = N3.frac (1212444290789528829241784733061347869957722457394798070508563743274297089013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F02AtanH2_exact : hsum (-q11EdgeS004G001082F02AtanDown ^ 2) 2 4 = q11EdgeS004G001082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G001082F02AtanDown = N3.frac (129378974537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129378974537 : Int) * (129378974537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16738919052245694364369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F02AtanDown ^ 2) = (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) := pow_two q11EdgeS004G001082F02AtanDown
  have hBridge8 : (q11EdgeS004G001082F02AtanDown ^ 2) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F02AtanDown ^ 2)) = N3.frac (-16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F02AtanH2 = N3.frac (1212444290789528829241784733061347869957722457394798070508563743274297089013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b5df8ae04a194c15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F02AtanH3 = N3.frac (143148133574182932382996591542305730012935622642079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2789c5bdc041a5d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16738919052245694364369 : Int) * (143148133574182932382996591542305730012935622642079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2396145020378302231888086990698932302144776628001173493941870844297683151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH3) = N3.frac (-2396145020378302231888086990698932302144776628001173493941870844297683151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2396145020378302231888086990698932302144776628001173493941870844297683151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212444290789528829241784733061347869957722457394798070508563743274297089013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH3)) = N3.frac (1212444290789528829241784733061347869957722457394798070508563743274297089013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212444290789528829241784733061347869957722457394798070508563743274297089013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212444290789528829241784733061347869957722457394798070508563743274297089013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH3)) = q11EdgeS004G001082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F02AtanDown ^ 2) 2 3 q11EdgeS004G001082F02AtanH3 q11EdgeS004G001082F02AtanH2 q11EdgeS004G001082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ca36170b5864946d : q11EdgeS004G001082F02AtanH1 = N3.frac (2446770019649767782194993149156247801180684148240928250890631888467592505657977091978744894363167483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F02AtanH1_exact : hsum (-q11EdgeS004G001082F02AtanDown ^ 2) 1 5 = q11EdgeS004G001082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G001082F02AtanDown = N3.frac (129378974537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129378974537 : Int) * (129378974537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16738919052245694364369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F02AtanDown ^ 2) = (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) := pow_two q11EdgeS004G001082F02AtanDown
  have hBridge8 : (q11EdgeS004G001082F02AtanDown ^ 2) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F02AtanDown ^ 2)) = N3.frac (-16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F02AtanH1 = N3.frac (2446770019649767782194993149156247801180684148240928250890631888467592505657977091978744894363167483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca36170b5864946d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F02AtanH2 = N3.frac (1212444290789528829241784733061347869957722457394798070508563743274297089013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b5df8ae04a194c15
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16738919052245694364369 : Int) * (1212444290789528829241784733061347869957722457394798070508563743274297089013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-20295006838883362971256921469584891185439575081005698398201168567071277618662743297776316048577797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH2) = N3.frac (-20295006838883362971256921469584891185439575081005698398201168567071277618662743297776316048577797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-20295006838883362971256921469584891185439575081005698398201168567071277618662743297776316048577797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2446770019649767782194993149156247801180684148240928250890631888467592505657977091978744894363167483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH2)) = N3.frac (2446770019649767782194993149156247801180684148240928250890631888467592505657977091978744894363167483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2446770019649767782194993149156247801180684148240928250890631888467592505657977091978744894363167483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2446770019649767782194993149156247801180684148240928250890631888467592505657977091978744894363167483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH2)) = q11EdgeS004G001082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F02AtanDown ^ 2) 1 4 q11EdgeS004G001082F02AtanH2 q11EdgeS004G001082F02AtanH1 q11EdgeS004G001082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_25bafbc3710cd610 : q11EdgeS004G001082F02AtanH0 = N3.frac (8906539542272759193256265398451770296831017856257698863693713827291081978250850201608885235106646153561869942283788889934613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F02AtanH0_exact : hsum (-q11EdgeS004G001082F02AtanDown ^ 2) 0 6 = q11EdgeS004G001082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G001082F02AtanDown = N3.frac (129378974537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129378974537 : Int) * (129378974537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16738919052245694364369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F02AtanDown ^ 2) = (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) := pow_two q11EdgeS004G001082F02AtanDown
  have hBridge8 : (q11EdgeS004G001082F02AtanDown ^ 2) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F02AtanDown ^ 2)) = N3.frac (-16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F02AtanH0 = N3.frac (8906539542272759193256265398451770296831017856257698863693713827291081978250850201608885235106646153561869942283788889934613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25bafbc3710cd610
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F02AtanH1 = N3.frac (2446770019649767782194993149156247801180684148240928250890631888467592505657977091978744894363167483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca36170b5864946d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16738919052245694364369 : Int) * (2446770019649767782194993149156247801180684148240928250890631888467592505657977091978744894363167483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-40956285298379069901494532538665847721412715895560608264520843122262032037504537782835914009031432363534548601781174613227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH1) = N3.frac (-40956285298379069901494532538665847721412715895560608264520843122262032037504537782835914009031432363534548601781174613227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-40956285298379069901494532538665847721412715895560608264520843122262032037504537782835914009031432363534548601781174613227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8906539542272759193256265398451770296831017856257698863693713827291081978250850201608885235106646153561869942283788889934613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH1)) = N3.frac (8906539542272759193256265398451770296831017856257698863693713827291081978250850201608885235106646153561869942283788889934613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8906539542272759193256265398451770296831017856257698863693713827291081978250850201608885235106646153561869942283788889934613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8906539542272759193256265398451770296831017856257698863693713827291081978250850201608885235106646153561869942283788889934613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082F02AtanDown ^ 2)) * q11EdgeS004G001082F02AtanH1)) = q11EdgeS004G001082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F02AtanDown ^ 2) 0 5 q11EdgeS004G001082F02AtanH1 q11EdgeS004G001082F02AtanH0 q11EdgeS004G001082F02AtanH1_exact hBridge33
theorem q11EdgeS004G001082F02AtanP0_exact : (q11EdgeS004G001082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G001082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a51c83592087cf3c : q11EdgeS004G001082F02AtanP1 = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F02AtanP1_exact : (q11EdgeS004G001082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G001082F02AtanP1 = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a51c83592087cf3c
  have hBridge2 : q11EdgeS004G001082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082F02AtanDown = N3.frac (129378974537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129378974537 : Int) * (129378974537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16738919052245694364369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F02AtanDown ^ 2) = (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) := pow_two q11EdgeS004G001082F02AtanDown
  have hBridge10 : (q11EdgeS004G001082F02AtanDown ^ 2) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16738919052245694364369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16738919052245694364369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F02AtanP0 * (q11EdgeS004G001082F02AtanDown ^ 2)) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16738919052245694364369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16738919052245694364369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F02AtanP0 * (q11EdgeS004G001082F02AtanDown ^ 2)) = q11EdgeS004G001082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F02AtanDown ^ 2) 0 q11EdgeS004G001082F02AtanP0 q11EdgeS004G001082F02AtanP1 q11EdgeS004G001082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1b46b831ffbfa0fa : q11EdgeS004G001082F02AtanP2 = N3.frac (280191411037633894857470933837058686936768161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F02AtanP2_exact : (q11EdgeS004G001082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G001082F02AtanP2 = N3.frac (280191411037633894857470933837058686936768161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b46b831ffbfa0fa
  have hBridge2 : q11EdgeS004G001082F02AtanP1 = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a51c83592087cf3c
  have hBridge3 : q11EdgeS004G001082F02AtanDown = N3.frac (129378974537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129378974537 : Int) * (129378974537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16738919052245694364369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F02AtanDown ^ 2) = (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) := pow_two q11EdgeS004G001082F02AtanDown
  have hBridge10 : (q11EdgeS004G001082F02AtanDown ^ 2) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16738919052245694364369 : Int) * (16738919052245694364369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (280191411037633894857470933837058686936768161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F02AtanP1 * (q11EdgeS004G001082F02AtanDown ^ 2)) = N3.frac (280191411037633894857470933837058686936768161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (280191411037633894857470933837058686936768161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (280191411037633894857470933837058686936768161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F02AtanP1 * (q11EdgeS004G001082F02AtanDown ^ 2)) = q11EdgeS004G001082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F02AtanDown ^ 2) 1 q11EdgeS004G001082F02AtanP1 q11EdgeS004G001082F02AtanP2 q11EdgeS004G001082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7dc52f19418069fe : q11EdgeS004G001082F02AtanP3 = N3.frac (4690101348493454542267229709476109217347961077773382389012012055409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F02AtanP3_exact : (q11EdgeS004G001082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G001082F02AtanP3 = N3.frac (4690101348493454542267229709476109217347961077773382389012012055409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7dc52f19418069fe
  have hBridge2 : q11EdgeS004G001082F02AtanP2 = N3.frac (280191411037633894857470933837058686936768161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b46b831ffbfa0fa
  have hBridge3 : q11EdgeS004G001082F02AtanDown = N3.frac (129378974537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129378974537 : Int) * (129378974537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16738919052245694364369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F02AtanDown ^ 2) = (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) := pow_two q11EdgeS004G001082F02AtanDown
  have hBridge10 : (q11EdgeS004G001082F02AtanDown ^ 2) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (280191411037633894857470933837058686936768161 : Int) * (16738919052245694364369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4690101348493454542267229709476109217347961077773382389012012055409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F02AtanP2 * (q11EdgeS004G001082F02AtanDown ^ 2)) = N3.frac (4690101348493454542267229709476109217347961077773382389012012055409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4690101348493454542267229709476109217347961077773382389012012055409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4690101348493454542267229709476109217347961077773382389012012055409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F02AtanP2 * (q11EdgeS004G001082F02AtanDown ^ 2)) = q11EdgeS004G001082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F02AtanDown ^ 2) 2 q11EdgeS004G001082F02AtanP2 q11EdgeS004G001082F02AtanP3 q11EdgeS004G001082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_22f9c75940014170 : q11EdgeS004G001082F02AtanP4 = N3.frac (78507226819260309204497159728729412364706839788242853574816127411034874744127479463321921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F02AtanP4_exact : (q11EdgeS004G001082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G001082F02AtanP4 = N3.frac (78507226819260309204497159728729412364706839788242853574816127411034874744127479463321921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22f9c75940014170
  have hBridge2 : q11EdgeS004G001082F02AtanP3 = N3.frac (4690101348493454542267229709476109217347961077773382389012012055409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7dc52f19418069fe
  have hBridge3 : q11EdgeS004G001082F02AtanDown = N3.frac (129378974537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129378974537 : Int) * (129378974537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16738919052245694364369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F02AtanDown ^ 2) = (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) := pow_two q11EdgeS004G001082F02AtanDown
  have hBridge10 : (q11EdgeS004G001082F02AtanDown ^ 2) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4690101348493454542267229709476109217347961077773382389012012055409 : Int) * (16738919052245694364369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (78507226819260309204497159728729412364706839788242853574816127411034874744127479463321921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F02AtanP3 * (q11EdgeS004G001082F02AtanDown ^ 2)) = N3.frac (78507226819260309204497159728729412364706839788242853574816127411034874744127479463321921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78507226819260309204497159728729412364706839788242853574816127411034874744127479463321921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (78507226819260309204497159728729412364706839788242853574816127411034874744127479463321921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F02AtanP3 * (q11EdgeS004G001082F02AtanDown ^ 2)) = q11EdgeS004G001082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F02AtanDown ^ 2) 3 q11EdgeS004G001082F02AtanP3 q11EdgeS004G001082F02AtanP4 q11EdgeS004G001082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_105286c710192141 : q11EdgeS004G001082F02AtanP5 = N3.frac (1314126114743890533482299542379865242080171730365071483517135028985902287701213422252087971218385872629319032849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F02AtanP5_exact : (q11EdgeS004G001082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G001082F02AtanP5 = N3.frac (1314126114743890533482299542379865242080171730365071483517135028985902287701213422252087971218385872629319032849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_105286c710192141
  have hBridge2 : q11EdgeS004G001082F02AtanP4 = N3.frac (78507226819260309204497159728729412364706839788242853574816127411034874744127479463321921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22f9c75940014170
  have hBridge3 : q11EdgeS004G001082F02AtanDown = N3.frac (129378974537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129378974537 : Int) * (129378974537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16738919052245694364369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F02AtanDown ^ 2) = (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) := pow_two q11EdgeS004G001082F02AtanDown
  have hBridge10 : (q11EdgeS004G001082F02AtanDown ^ 2) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78507226819260309204497159728729412364706839788242853574816127411034874744127479463321921 : Int) * (16738919052245694364369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1314126114743890533482299542379865242080171730365071483517135028985902287701213422252087971218385872629319032849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F02AtanP4 * (q11EdgeS004G001082F02AtanDown ^ 2)) = N3.frac (1314126114743890533482299542379865242080171730365071483517135028985902287701213422252087971218385872629319032849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1314126114743890533482299542379865242080171730365071483517135028985902287701213422252087971218385872629319032849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1314126114743890533482299542379865242080171730365071483517135028985902287701213422252087971218385872629319032849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F02AtanP4 * (q11EdgeS004G001082F02AtanDown ^ 2)) = q11EdgeS004G001082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F02AtanDown ^ 2) 4 q11EdgeS004G001082F02AtanP4 q11EdgeS004G001082F02AtanP5 q11EdgeS004G001082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a6e33c86eab4bd47 : q11EdgeS004G001082F02AtanP6 = N3.frac (21997050659140120731972011458563257620025859257036466075417284599610682394478862290492288686177704890614125776204169873677148886157281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F02AtanP6_exact : (q11EdgeS004G001082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G001082F02AtanP6 = N3.frac (21997050659140120731972011458563257620025859257036466075417284599610682394478862290492288686177704890614125776204169873677148886157281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a6e33c86eab4bd47
  have hBridge2 : q11EdgeS004G001082F02AtanP5 = N3.frac (1314126114743890533482299542379865242080171730365071483517135028985902287701213422252087971218385872629319032849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_105286c710192141
  have hBridge3 : q11EdgeS004G001082F02AtanDown = N3.frac (129378974537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129378974537 : Int) * (129378974537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16738919052245694364369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F02AtanDown ^ 2) = (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanDown) := pow_two q11EdgeS004G001082F02AtanDown
  have hBridge10 : (q11EdgeS004G001082F02AtanDown ^ 2) = N3.frac (16738919052245694364369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1314126114743890533482299542379865242080171730365071483517135028985902287701213422252087971218385872629319032849 : Int) * (16738919052245694364369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (21997050659140120731972011458563257620025859257036466075417284599610682394478862290492288686177704890614125776204169873677148886157281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F02AtanP5 * (q11EdgeS004G001082F02AtanDown ^ 2)) = N3.frac (21997050659140120731972011458563257620025859257036466075417284599610682394478862290492288686177704890614125776204169873677148886157281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21997050659140120731972011458563257620025859257036466075417284599610682394478862290492288686177704890614125776204169873677148886157281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (21997050659140120731972011458563257620025859257036466075417284599610682394478862290492288686177704890614125776204169873677148886157281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F02AtanP5 * (q11EdgeS004G001082F02AtanDown ^ 2)) = q11EdgeS004G001082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F02AtanDown ^ 2) 5 q11EdgeS004G001082F02AtanP5 q11EdgeS004G001082F02AtanP6 q11EdgeS004G001082F02AtanP5_exact hBridge19
def q11EdgeS004G001082F02AtanSeries : QI := ⟨((18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023 : Rat) / (45045 * 2 ^ 520)), ((18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G001082F02AtanShifted : QI := ⟨((18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023 : Rat) / (45045 * 2 ^ 520)), ((18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G001082F02AtanPositive : QI := ⟨((4286855937512664260021925866471275572643483410160000260368728161414582714035523325677700805613916220358022476243656546698156988506422970953373454598283563566719730986224124307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4286855937515722534068096550495652745849115253471136485464441867208673561328610092595994446804452631769230723312760522414823254801880324579083449544253215323682955259160624749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G001082F02AtanValue : QI := ⟨((1598322071217 : Rat) / 1099511627776), ((1598322071219 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a1ce67dff43854ea : q11EdgeS004G001082F02AtanSeries.lo = N3.frac (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d98680d872c4bec : q11EdgeS004G001082F02AtanSeries.hi = N3.frac (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F02AtanSeries_exact : atser q11EdgeS004G001082F02AtanRatio = q11EdgeS004G001082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082F02AtanRatio q11EdgeS004G001082F02AtanDown q11EdgeS004G001082F02AtanUp q11EdgeS004G001082F02AtanH0 q11EdgeS004G001082F02AtanP6 q11EdgeS004G001082F02AtanSeries
    q11EdgeS004G001082F02AtanDown_exact q11EdgeS004G001082F02AtanUp_exact q11EdgeS004G001082F02AtanH0_exact q11EdgeS004G001082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F02AtanDown = N3.frac (129378974537) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082F02AtanUp = N3.frac (64689487269) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G001082F02AtanH0 = N3.frac (8906539542272759193256265398451770296831017856257698863693713827291081978250850201608885235106646153561869942283788889934613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25bafbc3710cd610
  have hBridge7 : q11EdgeS004G001082F02AtanP6 = N3.frac (21997050659140120731972011458563257620025859257036466075417284599610682394478862290492288686177704890614125776204169873677148886157281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a6e33c86eab4bd47
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (129378974537 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129378974537 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G001082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (129378974537 : Int) * (8906539542272759193256265398451770296831017856257698863693713827291081978250850201608885235106646153561869942283788889934613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1152318952652490946773035023102005748456273191016557147396042835028057710951296336032557279265818031181150163116839982418733790921949181 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanH0) = N3.frac (1152318952652490946773035023102005748456273191016557147396042835028057710951296336032557279265818031181150163116839982418733790921949181) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (129378974537 : Int) * (21997050659140120731972011458563257620025859257036466075417284599610682394478862290492288686177704890614125776204169873677148886157281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2845955857117988746496912672294127938225096866097666682451877185862712717628474913666331315123838464899865349092034654599698352300900770276153897 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanP6) = N3.frac (2845955857117988746496912672294127938225096866097666682451877185862712717628474913666331315123838464899865349092034654599698352300900770276153897) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2845955857117988746496912672294127938225096866097666682451877185862712717628474913666331315123838464899865349092034654599698352300900770276153897 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2845955857117988746496912672294127938225096866097666682451877185862712717628474913666331315123838464899865349092034654599698352300900770276153897 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanP6) / (13 : Rat)) = N3.frac (2845955857117988746496912672294127938225096866097666682451877185862712717628474913666331315123838464899865349092034654599698352300900770276153897) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1152318952652490946773035023102005748456273191016557147396042835028057710951296336032557279265818031181150163116839982418733790921949181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2845955857117988746496912672294127938225096866097666682451877185862712717628474913666331315123838464899865349092034654599698352300900770276153897 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanH0) - ((q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanP6) / (13 : Rat))) = N3.frac (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1152318952652490946773035023102005748456273191016557147396042835028057710951296336032557279265818031181150163116839982418733790921949181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2845955857117988746496912672294127938225096866097666682451877185862712717628474913666331315123838464899865349092034654599698352300900770276153897 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18109885745817349169146824781214083733505673232175770969481073755067337127791806993591039562424360872405752596650933303602308217965166303151292730808370298197233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanH0) + ((q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanP6) / (13 : Rat))) = N3.frac (18109885745817349169146824781214083733505673232175770969481073755067337127791806993591039562424360872405752596650933303602308217965166303151292730808370298197233) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((64689487269 : Int) * 1099511627776 - (129378974537 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G001082F02AtanUp - q11EdgeS004G001082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18109885745817349169146824781214083733505673232175770969481073755067337127791806993591039562424360872405752596650933303602308217965166303151292730808370298197233 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanH0) + ((q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G001082F02AtanUp - q11EdgeS004G001082F02AtanDown)) = N3.frac (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G001082F02AtanSeries.lo = N3.frac (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1ce67dff43854ea
  have hBridge52 : q11EdgeS004G001082F02AtanSeries.hi = N3.frac (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d98680d872c4bec
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanH0) - ((q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanP6) / (13 : Rat))) = q11EdgeS004G001082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanH0) + ((q11EdgeS004G001082F02AtanDown * q11EdgeS004G001082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G001082F02AtanUp - q11EdgeS004G001082F02AtanDown)) = q11EdgeS004G001082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_51fd5a6ad50442eb : q11EdgeS004G001082F02AtanShifted.lo = N3.frac (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07e0e15aab8d9473 : q11EdgeS004G001082F02AtanShifted.hi = N3.frac (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F02AtanShifted_exact : atanS q11EdgeS004G001082F02AtanReduced = q11EdgeS004G001082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082F02AtanReduced q11EdgeS004G001082F02AtanRatio q11EdgeS004G001082F02AtanIndex q11EdgeS004G001082F02AtanSeries q11EdgeS004G001082F02AtanShifted
    q11EdgeS004G001082F02AtanIndex_exact q11EdgeS004G001082F02AtanRatio_exact q11EdgeS004G001082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F02AtanSeries.lo = N3.frac (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1ce67dff43854ea
  have hBridge5 : q11EdgeS004G001082F02AtanSeries.hi = N3.frac (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d98680d872c4bec
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G001082F02AtanSeries.lo) = N3.frac (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G001082F02AtanSeries.hi) = N3.frac (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G001082F02AtanShifted.lo = N3.frac (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51fd5a6ad50442eb
  have hBridge17 : q11EdgeS004G001082F02AtanShifted.hi = N3.frac (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07e0e15aab8d9473
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G001082F02AtanSeries.lo) = q11EdgeS004G001082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G001082F02AtanSeries.hi) = q11EdgeS004G001082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G001082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2f1048fd6c00b6de : q11EdgeS004G001082F02AtanPositive.lo = N3.frac (4286855937512664260021925866471275572643483410160000260368728161414582714035523325677700805613916220358022476243656546698156988506422970953373454598283563566719730986224124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d19ecae42fd57d8 : q11EdgeS004G001082F02AtanPositive.hi = N3.frac (4286855937515722534068096550495652745849115253471136485464441867208673561328610092595994446804452631769230723312760522414823254801880324579083449544253215323682955259160624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F02AtanPositive_exact : atanP q11EdgeS004G001082F02AtanMagnitude = q11EdgeS004G001082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082F02AtanMagnitude q11EdgeS004G001082F02AtanReduced q11EdgeS004G001082F02AtanShifted q11EdgeS004G001082F02AtanPositive
    q11EdgeS004G001082F02AtanReduced_exact q11EdgeS004G001082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F02AtanMagnitude = N3.frac (25328012544140672775229) (2980334365950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt7 : (1 : Int) * 2980334365950000000000 < (25328012544140672775229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22347678178190672775228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G001082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G001082F02AtanShifted.lo = N3.frac (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51fd5a6ad50442eb
  have hBridge24 : q11EdgeS004G001082F02AtanShifted.hi = N3.frac (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07e0e15aab8d9473
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18109885745957968332595808651276667780721706408418216572817417380557787853038131863566175904782680060818247592491827707714671979293491757215766271619992139175153 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4286855937512664260021925866471275572643483410160000260368728161414582714035523325677700805613916220358022476243656546698156988506422970953373454598283563566719730986224124307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082F02AtanShifted.hi) = N3.frac (4286855937512664260021925866471275572643483410160000260368728161414582714035523325677700805613916220358022476243656546698156988506422970953373454598283563566719730986224124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18109885745797626695056997119200860128686674925563871048199016924957945618893778394457874231272653196391944396089177236733100417808790393569847488470356551691023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4286855937515722534068096550495652745849115253471136485464441867208673561328610092595994446804452631769230723312760522414823254801880324579083449544253215323682955259160624749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082F02AtanShifted.lo) = N3.frac (4286855937515722534068096550495652745849115253471136485464441867208673561328610092595994446804452631769230723312760522414823254801880324579083449544253215323682955259160624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G001082F02AtanPositive.lo = N3.frac (4286855937512664260021925866471275572643483410160000260368728161414582714035523325677700805613916220358022476243656546698156988506422970953373454598283563566719730986224124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f1048fd6c00b6de
  have hBridge46 : q11EdgeS004G001082F02AtanPositive.hi = N3.frac (4286855937515722534068096550495652745849115253471136485464441867208673561328610092595994446804452631769230723312760522414823254801880324579083449544253215323682955259160624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d19ecae42fd57d8
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4286855937512664260021925866471275572643483410160000260368728161414582714035523325677700805613916220358022476243656546698156988506422970953373454598283563566719730986224124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4286855937512664260021925866471275572643483410160000260368728161414582714035523325677700805613916220358022476243656546698156988506422970953373454598283563566719730986224124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082F02AtanShifted.hi) = q11EdgeS004G001082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4286855937515722534068096550495652745849115253471136485464441867208673561328610092595994446804452631769230723312760522414823254801880324579083449544253215323682955259160624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4286855937515722534068096550495652745849115253471136485464441867208673561328610092595994446804452631769230723312760522414823254801880324579083449544253215323682955259160624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082F02AtanShifted.lo) = q11EdgeS004G001082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G001082F02AtanValue_exact : atanI q11EdgeS004G001082F02AtanArgument = q11EdgeS004G001082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082F02AtanArgument q11EdgeS004G001082F02AtanMagnitude q11EdgeS004G001082F02AtanPositive q11EdgeS004G001082F02AtanValue
    q11EdgeS004G001082F02AtanMagnitude_exact q11EdgeS004G001082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F02AtanArgument = N3.frac (25328012544140672775229) (2980334365950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt7 : (0 : Int) * 2980334365950000000000 ≤ (25328012544140672775229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25328012544140672775229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082F02AtanPositive.lo = N3.frac (4286855937512664260021925866471275572643483410160000260368728161414582714035523325677700805613916220358022476243656546698156988506422970953373454598283563566719730986224124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f1048fd6c00b6de
  have hBridge10 : q11EdgeS004G001082F02AtanPositive.hi = N3.frac (4286855937515722534068096550495652745849115253471136485464441867208673561328610092595994446804452631769230723312760522414823254801880324579083449544253215323682955259160624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d19ecae42fd57d8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1598322071217 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4286855937512664260021925866471275572643483410160000260368728161414582714035523325677700805613916220358022476243656546698156988506422970953373454598283563566719730986224124307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1724098929152504240832120683973762153901932733536705416257664486369107948028913844065094993770850168606209112938563940682728269047945330085910449974315464640112748749737951232 rfl
  have hInt13 : (4286855937512664260021925866471275572643483410160000260368728161414582714035523325677700805613916220358022476243656546698156988506422970953373454598283563566719730986224124307 : Int) * 1099511627776 < ((1598322071217 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1224898669501129969862761913898221922330040085743491652587832707148698989152057462429243032405556886571024700791954927289475557374242820515833220530953373759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS004G001082F02AtanPositive.lo) = N3.frac (1598322071217) 1099511627776 := root129_rdn_cert (1598322071217 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1598322071219 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4286855937515722534068096550495652745849115253471136485464441867208673561328610092595994446804452631769230723312760522414823254801880324579083449544253215323682955259160624749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2137709205189092601311542262003538087276728397324626405546157482096175456786091155327529244929644139295068797232947699377124682019409166239991753463539689145878453218101428223 rfl
  have hInt17 : (4286855937515722534068096550495652745849115253471136485464441867208673561328610092595994446804452631769230723312760522414823254801880324579083449544253215323682955259160624749 : Int) * 1099511627776 ≤ (1598322071219 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 811288393464541609383340335868445988955244421955570663299339711421631480394880151166808781246762915882165016497571168595079144402778984361751917041729149254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS004G001082F02AtanPositive.hi) = N3.frac (1598322071219) 1099511627776 := root129_rup_cert (1598322071219 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082F02AtanValue.lo = N3.frac (1598322071217) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G001082F02AtanValue.hi = N3.frac (1598322071219) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1598322071217 : Int) * 1099511627776 = (1598322071217 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082F02AtanPositive.lo) = q11EdgeS004G001082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1598322071219 : Int) * 1099511627776 = (1598322071219 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082F02AtanPositive.hi) = q11EdgeS004G001082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082F02 : EV := ⟨⟨((3833159419787 : Rat) / 1099511627776), ((3833159420669 : Rat) / 1099511627776)⟩, ⟨((3438818494549 : Rat) / 2199023255552), ((429852311865 : Rat) / 274877906944)⟩, ⟨((1598322071217 : Rat) / 1099511627776), ((1598322071219 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G001082F02AtU_exact : edge q11EdgeS004G001082F02U q11EdgeS004G001082Y = q11EdgeS004G001082F02 := by
  refine q11Edge082_exact q11EdgeS004G001082F02U q11EdgeS004G001082Y q11EdgeS004G001082F02LogArgument q11EdgeS004G001082F02AtanArgument q11EdgeS004G001082F02LogValue q11EdgeS004G001082F02AtanValue q11EdgeS004G001082F02
    q11EdgeS004G001082F02LogArgument_exact q11EdgeS004G001082F02AtanArgument_exact q11EdgeS004G001082F02LogValue_exact q11EdgeS004G001082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F02U = N3.frac (25328012544140672775229) (5338757572619232605000) := rfl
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
  have hInt18 : (0 : Int) * 5338757572619232605000 ≤ (25328012544140672775229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25328012544140672775229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082F02LogValue.lo = N3.frac (3438818494549) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G001082F02LogValue.hi = N3.frac (429852311865) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3438818494549 : Int) * (2199023255552 : Int) = (3438818494549 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F02LogValue.lo) = N3.frac (3438818494549) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (429852311865 : Int) * (274877906944 : Int) = (429852311865 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F02LogValue.hi) = N3.frac (429852311865) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082F02AtanValue.lo = N3.frac (1598322071217) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G001082F02AtanValue.hi = N3.frac (1598322071219) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3438818494549 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1239795238997 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F02LogValue.lo) - (1 : Rat)) = N3.frac (1239795238997) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (25328012544140672775229 : Int) * (1239795238997 : Int) * (11740052057944037938735045672960000 : Int) = (31401549365481899415353409316405313 : Int) * 5338757572619232605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F02LogValue.lo) - (1 : Rat))) = N3.frac (31401549365481899415353409316405313) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (1598322071217 : Int) * (9171915670268779639636754432 : Int) = (7443022182350638187283046875 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082F02AtanValue.lo) = N3.frac (7443022182350638187283046875) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31401549365481899415353409316405313 : Int) * 9171915670268779639636754432 + (7443022182350638187283046875 : Int) * 11740052057944037938735045672960000) * (11740052057944037938735045672960000 : Int) = (40928617758890716295075709316405313 : Int) * 11740052057944037938735045672960000 * 9171915670268779639636754432 := rfl
  have hBridge57 : ((q11EdgeS004G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F02AtanValue.lo)) = N3.frac (40928617758890716295075709316405313) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((429852311865 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (154974404921 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F02LogValue.hi) - (1 : Rat)) = N3.frac (154974404921) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1467506507243004742341880709120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (25328012544140672775229 : Int) * (154974404921 : Int) * (1467506507243004742341880709120000 : Int) = (3925193671859824008653699864501909 : Int) * 5338757572619232605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F02LogValue.hi) - (1 : Rat))) = N3.frac (3925193671859824008653699864501909) (1467506507243004742341880709120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (1598322071219 : Int) * (9171915670268779639636754432 : Int) = (7443022182359951732176640625 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082F02AtanValue.hi) = N3.frac (7443022182359951732176640625) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1467506507243004742341880709120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1467506507243004742341880709120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3925193671859824008653699864501909 : Int) * 9171915670268779639636754432 + (7443022182359951732176640625 : Int) * 1467506507243004742341880709120000) * (1467506507243004742341880709120000 : Int) = (5116077221037416285801962364501909 : Int) * 1467506507243004742341880709120000 * 9171915670268779639636754432 := rfl
  have hBridge77 : ((q11EdgeS004G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F02AtanValue.hi)) = N3.frac (5116077221037416285801962364501909) (1467506507243004742341880709120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11740052057944037938735045672960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3833159419787 : Int) * 11740052057944037938735045672960000 ≤ (40928617758890716295075709316405313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1688800335757959152315362745253888 rfl
  have hInt80 : (40928617758890716295075709316405313 : Int) * 1099511627776 < ((3833159419787 : Int)+1) * 11740052057944037938735045672960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10051251722186078786419682927706111 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F02AtanValue.lo))) = N3.frac (3833159419787) 1099511627776 := root129_rdn_cert (3833159419787 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1467506507243004742341880709120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3833159420669 : Int)-1) * 1467506507243004742341880709120000 < (5116077221037416285801962364501909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447927752667608404599579957264383 rfl
  have hInt84 : (5116077221037416285801962364501909 : Int) * 1099511627776 ≤ (3833159420669 : Int) * 1467506507243004742341880709120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1019578754575396337742300751855616 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F02AtanValue.hi))) = N3.frac (3833159420669) 1099511627776 := root129_rup_cert (3833159420669 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082F02.g.lo = N3.frac (3833159419787) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3833159419787 : Int) * 1099511627776 = (3833159419787 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F02AtanValue.lo))) = q11EdgeS004G001082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082F02.g.hi = N3.frac (3833159420669) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3833159420669 : Int) * 1099511627776 = (3833159420669 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F02AtanValue.hi))) = q11EdgeS004G001082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082F02.l.lo = N3.frac (3438818494549) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3438818494549 : Int) * 2199023255552 = (3438818494549 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F02LogValue.lo) = q11EdgeS004G001082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082F02.l.hi = N3.frac (429852311865) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (429852311865 : Int) * 274877906944 = (429852311865 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F02LogValue.hi) = q11EdgeS004G001082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082F02.a.lo = N3.frac (1598322071217) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1598322071217 : Int) * 1099511627776 = (1598322071217 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G001082F02AtanValue.lo = q11EdgeS004G001082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082F02.a.hi = N3.frac (1598322071219) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1598322071219 : Int) * 1099511627776 = (1598322071219 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G001082F02AtanValue.hi = q11EdgeS004G001082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082F02_exact : edge (q11EdgeS004G001082X + frequencyEdge 2) q11EdgeS004G001082Y = q11EdgeS004G001082F02 := by
  rw [q11EdgeS004G001082F02U_exact]
  exact q11EdgeS004G001082F02AtU_exact

end Li2Lean.P0.Q11Data
end
