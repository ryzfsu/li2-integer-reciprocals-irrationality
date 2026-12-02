/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G025.Coordinates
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
def q11EdgeS002G025082E2U : Rat := ((1961297906541292797001 : Rat) / 5032881635875131245000)
def q11EdgeS002G025082E2LogArgument : Rat := ((4708862411667136504397386651897165794594001 : Rat) / 25329897560729137168116225845975250025000000)
def q11EdgeS002G025082E2AtanArgument : Rat := ((1961297906541292797001 : Rat) / 928532677650000000000)
theorem q11EdgeS002G025082E2U_exact : q11EdgeS002G025082X - 2 = q11EdgeS002G025082E2U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027061178291555287001 : Int) * 1 - (2 : Int) * 5032881635875131245000) * (5032881635875131245000 : Int) = (1961297906541292797001 : Int) * 5032881635875131245000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082X - (2 : Rat)) = N3.frac (1961297906541292797001) (5032881635875131245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082E2U = N3.frac (1961297906541292797001) (5032881635875131245000) := rfl
  have hInt9 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1961297906541292797001 : Int) * 5032881635875131245000 = (1961297906541292797001 : Int) * 5032881635875131245000 := rfl
  have hBridge12 : (q11EdgeS002G025082X - (2 : Rat)) = q11EdgeS002G025082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G025082E2LogArgument_exact : q11EdgeS002G025082E2U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082E2LogArgument := by
  have hBridge1 : q11EdgeS002G025082E2U = N3.frac (1961297906541292797001) (5032881635875131245000) := rfl
  have hInt2 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961297906541292797001 : Int) * (1961297906541292797001 : Int) * (25329897560729137168116225845975250025000000 : Int) = (3846689478203257694874886651897165794594001 : Int) * 5032881635875131245000 * 5032881635875131245000 := rfl
  have hBridge6 : (q11EdgeS002G025082E2U * q11EdgeS002G025082E2U) = N3.frac (3846689478203257694874886651897165794594001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E2U ^ 2) = (q11EdgeS002G025082E2U * q11EdgeS002G025082E2U) := pow_two q11EdgeS002G025082E2U
  have hBridge8 : (q11EdgeS002G025082E2U ^ 2) = N3.frac (3846689478203257694874886651897165794594001) (25329897560729137168116225845975250025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt10 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (810945570000000 : Int) * (810945570000000 : Int) * (19320682336896044826083580287161 : Int) = (657632717502624900000000000000 : Int) * 4395529812991381 * 4395529812991381 := rfl
  have hBridge14 : (q11EdgeS002G025082Y * q11EdgeS002G025082Y) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G025082Y ^ 2) = (q11EdgeS002G025082Y * q11EdgeS002G025082Y) := pow_two q11EdgeS002G025082Y
  have hBridge16 : (q11EdgeS002G025082Y ^ 2) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := hBridge15.trans hBridge14
  have hInt17 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3846689478203257694874886651897165794594001 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 25329897560729137168116225845975250025000000) * (25329897560729137168116225845975250025000000 : Int) = (4708862411667136504397386651897165794594001 : Int) * 25329897560729137168116225845975250025000000 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082E2U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (4708862411667136504397386651897165794594001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082E2LogArgument = N3.frac (4708862411667136504397386651897165794594001) (25329897560729137168116225845975250025000000) := rfl
  have hInt23 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4708862411667136504397386651897165794594001 : Int) * 25329897560729137168116225845975250025000000 = (4708862411667136504397386651897165794594001 : Int) * 25329897560729137168116225845975250025000000 := rfl
  have hBridge26 : ((q11EdgeS002G025082E2U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082E2AtanArgument_exact : q11EdgeS002G025082E2U / q11EdgeS002G025082Y = q11EdgeS002G025082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G025082E2U = N3.frac (1961297906541292797001) (5032881635875131245000) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1961297906541292797001 : Int) * 4395529812991381 * (928532677650000000000 : Int) = (1961297906541292797001 : Int) * 5032881635875131245000 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082E2U / q11EdgeS002G025082Y) = N3.frac (1961297906541292797001) (928532677650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082E2AtanArgument = N3.frac (1961297906541292797001) (928532677650000000000) := rfl
  have hInt10 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1961297906541292797001 : Int) * 928532677650000000000 = (1961297906541292797001 : Int) * 928532677650000000000 := rfl
  have hBridge13 : (q11EdgeS002G025082E2U / q11EdgeS002G025082Y) = q11EdgeS002G025082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082E2LogK : Int := -2
def q11EdgeS002G025082E2LogDown : Rat := ((51100176805 : Rat) / 68719476736)
def q11EdgeS002G025082E2LogUp : Rat := ((817602828881 : Rat) / 1099511627776)
def q11EdgeS002G025082E2LogY : Rat := ((-17619299931 : Rat) / 119819653541)
theorem q11EdgeS002G025082E2LogK_exact : logRed q11EdgeS002G025082E2LogArgument = q11EdgeS002G025082E2LogK := by
  have hBridge1 : q11EdgeS002G025082E2LogArgument = N3.frac (4708862411667136504397386651897165794594001) (25329897560729137168116225845975250025000000) := rfl
  have hInt2 : (25329897560729137168116225845975250025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9010716183238016532951537181655895783593999 : Int) * 4708862411667136504397386651897165794594001 + (1675104395338457939649807346289952086182833 : Int) * 25329897560729137168116225845975250025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082E2LogArgument.num = (4708862411667136504397386651897165794594001 : Int) ∧ q11EdgeS002G025082E2LogArgument.den = (25329897560729137168116225845975250025000000 : Nat) := N3.canonical hInt2 (-9010716183238016532951537181655895783593999) (1675104395338457939649807346289952086182833) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4708862411667136504397386651897165794594001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4708862411667136504397386651897165794594001 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4708862411667136504397386651897165794594001 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25329897560729137168116225845975250025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25329897560729137168116225845975250025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25329897560729137168116225845975250025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3166237195091142146014528230746906253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4708862411667136504397386651897165794594001 : Int) * 8 * (3166237195091142146014528230746906253125000 : Int) = (4708862411667136504397386651897165794594001 : Int) * 25329897560729137168116225845975250025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G025082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4708862411667136504397386651897165794594001) (3166237195091142146014528230746906253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3166237195091142146014528230746906253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3166237195091142146014528230746906253124999 rfl
  have hInt42 : (4 : Int) * 3166237195091142146014528230746906253125000 < (4708862411667136504397386651897165794594001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1461638454636840929134047032703872371282002 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G025082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G025082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4708862411667136504397386651897165794594001 : Int) - (Nat.log2 25329897560729137168116225845975250025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G025082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G025082E2LogDown_exact : rdn (q11EdgeS002G025082E2LogArgument / pow2z q11EdgeS002G025082E2LogK) = q11EdgeS002G025082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G025082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G025082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G025082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G025082E2LogArgument = N3.frac (4708862411667136504397386651897165794594001) (25329897560729137168116225845975250025000000) := rfl
  have hInt11 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4708862411667136504397386651897165794594001 : Int) * 4 * (6332474390182284292029056461493812506250000 : Int) = (4708862411667136504397386651897165794594001 : Int) * 25329897560729137168116225845975250025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082E2LogArgument / pow2z q11EdgeS002G025082E2LogK) = N3.frac (4708862411667136504397386651897165794594001) (6332474390182284292029056461493812506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6332474390182284292029056461493812506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (817602828880 : Int) * 6332474390182284292029056461493812506250000 ≤ (4708862411667136504397386651897165794594001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2165735811416581513323545648675820054571776 rfl
  have hInt19 : (4708862411667136504397386651897165794594001 : Int) * 1099511627776 < ((817602828880 : Int)+1) * 6332474390182284292029056461493812506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4166738578765702778705510812817992451678223 rfl
  have hBridge20 : (rdn (q11EdgeS002G025082E2LogArgument / pow2z q11EdgeS002G025082E2LogK)) = N3.frac (817602828880) 1099511627776 := root129_rdn_cert (817602828880 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G025082E2LogDown = N3.frac (51100176805) (68719476736) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (817602828880 : Int) * 68719476736 = (51100176805 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G025082E2LogArgument / pow2z q11EdgeS002G025082E2LogK)) = q11EdgeS002G025082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G025082E2LogUp_exact : rup (q11EdgeS002G025082E2LogArgument / pow2z q11EdgeS002G025082E2LogK) = q11EdgeS002G025082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G025082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G025082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G025082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G025082E2LogArgument = N3.frac (4708862411667136504397386651897165794594001) (25329897560729137168116225845975250025000000) := rfl
  have hInt18 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4708862411667136504397386651897165794594001 : Int) * 4 * (6332474390182284292029056461493812506250000 : Int) = (4708862411667136504397386651897165794594001 : Int) * 25329897560729137168116225845975250025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G025082E2LogArgument / pow2z q11EdgeS002G025082E2LogK) = N3.frac (4708862411667136504397386651897165794594001) (6332474390182284292029056461493812506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6332474390182284292029056461493812506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((817602828881 : Int)-1) * 6332474390182284292029056461493812506250000 < (4708862411667136504397386651897165794594001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2165735811416581513323545648675820054571775 rfl
  have hInt26 : (4708862411667136504397386651897165794594001 : Int) * 1099511627776 ≤ (817602828881 : Int) * 6332474390182284292029056461493812506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4166738578765702778705510812817992451678224 rfl
  have hBridge27 : (rup (q11EdgeS002G025082E2LogArgument / pow2z q11EdgeS002G025082E2LogK)) = N3.frac (817602828881) 1099511627776 := root129_rup_cert (817602828881 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G025082E2LogUp = N3.frac (817602828881) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (817602828881 : Int) * 1099511627776 = (817602828881 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G025082E2LogArgument / pow2z q11EdgeS002G025082E2LogK)) = q11EdgeS002G025082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G025082E2LogY_exact : logCoordinate q11EdgeS002G025082E2LogDown = q11EdgeS002G025082E2LogY := by
  have hBridge1 : q11EdgeS002G025082E2LogDown = N3.frac (51100176805) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((51100176805 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-17619299931 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082E2LogDown - (1 : Rat)) = N3.frac (-17619299931) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((51100176805 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (119819653541 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082E2LogDown + (1 : Rat)) = N3.frac (119819653541) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17619299931 : Int) * 68719476736 * (119819653541 : Int) = (-17619299931 : Int) * 68719476736 * (119819653541 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082E2LogDown - (1 : Rat)) / (q11EdgeS002G025082E2LogDown + (1 : Rat))) = N3.frac (-17619299931) (119819653541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082E2LogDown = ((q11EdgeS002G025082E2LogDown - (1 : Rat)) / (q11EdgeS002G025082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082E2LogDown = N3.frac (-17619299931) (119819653541) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082E2LogY = N3.frac (-17619299931) (119819653541) := rfl
  have hInt23 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17619299931 : Int) * 119819653541 = (-17619299931 : Int) * 119819653541 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082E2LogDown = q11EdgeS002G025082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082E2LogH0 : Rat := ((33791175335221503455962893131186296568263572138297737830088631914032443610990565295621447993213019185756781401076 : Rat) / 33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055)
def q11EdgeS002G025082E2LogH1 : Rat := ((2367406405417608979904321271224385842190136607641160898990558547812815360073019406468732983 : Rat) / 7009845082179962412279303707538378859094590795024996441544271994969235441838025929766024965)
def q11EdgeS002G025082E2LogH2 : Rat := ((33062110551466404034338651877747202024574661595383834570152353971616 : Rat) / 162753765940456397504518816868711902589311366246492305530907908638255)
def q11EdgeS002G025082E2LogH3 : Rat := ((329440670031959402854518253825538989919982913 : Rat) / 2267278778682786015240210124759054525330017371)
def q11EdgeS002G025082E2LogH4 : Rat := ((160718200692064841668340 : Rat) / 1421318188093842110029419)
def q11EdgeS002G025082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082E2LogP1 : Rat := ((310439730058536604761 : Rat) / 14356749374685273838681)
def q11EdgeS002G025082E2LogP2 : Rat := ((96372825998817075557669643156945527867121 : Rat) / 206116252607526001385473647705368593211819761)
def q11EdgeS002G025082E2LogP3 : Rat := ((29917954088051091280705943656295698859462547774094173303963081 : Rat) / 2959159380735570863718523943067489137987479386299860100561961975241)
def q11EdgeS002G025082E2LogP4 : Rat := ((9287721590998272457097698281129066682964977829582533798989737733095254387432828641 : Rat) / 42483909588969469165329113379020477933906610878939372372995587848298396617200157150097121)
def q11EdgeS002G025082E2LogP5 : Rat := ((2883277783568345819950318008270091849656924558121122004089648849253288935093207731690213585594457759801 : Rat) / 609930842425623135550660704038063217870762186916149863143531039429731579227071673141164642556715757199636537401)
def q11EdgeS002G025082E2LogP6 : Rat := ((895083976814733004924917695394503314789063348394025248552180176076257718922341177432708032839894723600642710847580611012561 : Rat) / 8756624240595327242595808107317108234740436258758153981359367372671808484119178775680931780065225926475689712551728829816766297008081)
theorem q11EdgeS002G025082E2LogH6_exact : hsum (q11EdgeS002G025082E2LogY ^ 2) 6 0 = q11EdgeS002G025082E2LogH6 := by
  have hBridge1 : q11EdgeS002G025082E2LogY = N3.frac (-17619299931) (119819653541) := rfl
  have hInt2 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17619299931 : Int) * (-17619299931 : Int) * (14356749374685273838681 : Int) = (310439730058536604761 : Int) * 119819653541 * 119819653541 := rfl
  have hBridge6 : (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) = N3.frac (310439730058536604761) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E2LogY ^ 2) = (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) := pow_two q11EdgeS002G025082E2LogY
  have hBridge8 : (q11EdgeS002G025082E2LogY ^ 2) = N3.frac (310439730058536604761) (14356749374685273838681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082E2LogH5_exact : hsum (q11EdgeS002G025082E2LogY ^ 2) 5 1 = q11EdgeS002G025082E2LogH5 := by
  have hBridge1 : q11EdgeS002G025082E2LogY = N3.frac (-17619299931) (119819653541) := rfl
  have hInt2 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17619299931 : Int) * (-17619299931 : Int) * (14356749374685273838681 : Int) = (310439730058536604761 : Int) * 119819653541 * 119819653541 := rfl
  have hBridge6 : (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) = N3.frac (310439730058536604761) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E2LogY ^ 2) = (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) := pow_two q11EdgeS002G025082E2LogY
  have hBridge8 : (q11EdgeS002G025082E2LogY ^ 2) = N3.frac (310439730058536604761) (14356749374685273838681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (310439730058536604761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14356749374685273838681 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH6)) = q11EdgeS002G025082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082E2LogY ^ 2) 5 0 q11EdgeS002G025082E2LogH6 q11EdgeS002G025082E2LogH5 q11EdgeS002G025082E2LogH6_exact hBridge32
theorem q11EdgeS002G025082E2LogH4_exact : hsum (q11EdgeS002G025082E2LogY ^ 2) 4 2 = q11EdgeS002G025082E2LogH4 := by
  have hBridge1 : q11EdgeS002G025082E2LogY = N3.frac (-17619299931) (119819653541) := rfl
  have hInt2 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17619299931 : Int) * (-17619299931 : Int) * (14356749374685273838681 : Int) = (310439730058536604761 : Int) * 119819653541 * 119819653541 := rfl
  have hBridge6 : (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) = N3.frac (310439730058536604761) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E2LogY ^ 2) = (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) := pow_two q11EdgeS002G025082E2LogY
  have hBridge8 : (q11EdgeS002G025082E2LogY ^ 2) = N3.frac (310439730058536604761) (14356749374685273838681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E2LogH4 = N3.frac (160718200692064841668340) (1421318188093842110029419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157924243121538012225491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (310439730058536604761 : Int) * (1 : Int) * (157924243121538012225491 : Int) = (310439730058536604761 : Int) * 14356749374685273838681 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH5) = N3.frac (310439730058536604761) (157924243121538012225491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157924243121538012225491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1421318188093842110029419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157924243121538012225491 + (310439730058536604761 : Int) * 9) * (1421318188093842110029419 : Int) = (160718200692064841668340 : Int) * 9 * 157924243121538012225491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH5)) = N3.frac (160718200692064841668340) (1421318188093842110029419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1421318188093842110029419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1421318188093842110029419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160718200692064841668340 : Int) * 1421318188093842110029419 = (160718200692064841668340 : Int) * 1421318188093842110029419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH5)) = q11EdgeS002G025082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082E2LogY ^ 2) 4 1 q11EdgeS002G025082E2LogH5 q11EdgeS002G025082E2LogH4 q11EdgeS002G025082E2LogH5_exact hBridge32
theorem q11EdgeS002G025082E2LogH3_exact : hsum (q11EdgeS002G025082E2LogY ^ 2) 3 3 = q11EdgeS002G025082E2LogH3 := by
  have hBridge1 : q11EdgeS002G025082E2LogY = N3.frac (-17619299931) (119819653541) := rfl
  have hInt2 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17619299931 : Int) * (-17619299931 : Int) * (14356749374685273838681 : Int) = (310439730058536604761 : Int) * 119819653541 * 119819653541 := rfl
  have hBridge6 : (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) = N3.frac (310439730058536604761) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E2LogY ^ 2) = (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) := pow_two q11EdgeS002G025082E2LogY
  have hBridge8 : (q11EdgeS002G025082E2LogY ^ 2) = N3.frac (310439730058536604761) (14356749374685273838681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E2LogH3 = N3.frac (329440670031959402854518253825538989919982913) (2267278778682786015240210124759054525330017371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082E2LogH4 = N3.frac (160718200692064841668340) (1421318188093842110029419) := rfl
  have hInt19 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1421318188093842110029419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2267278778682786015240210124759054525330017371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (310439730058536604761 : Int) * (160718200692064841668340 : Int) * (2267278778682786015240210124759054525330017371 : Int) = (5543701648704257820202521717102629158551860 : Int) * 14356749374685273838681 * 1421318188093842110029419 := rfl
  have hBridge23 : ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH4) = N3.frac (5543701648704257820202521717102629158551860) (2267278778682786015240210124759054525330017371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2267278778682786015240210124759054525330017371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2267278778682786015240210124759054525330017371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2267278778682786015240210124759054525330017371 + (5543701648704257820202521717102629158551860 : Int) * 7) * (2267278778682786015240210124759054525330017371 : Int) = (329440670031959402854518253825538989919982913 : Int) * 7 * 2267278778682786015240210124759054525330017371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH4)) = N3.frac (329440670031959402854518253825538989919982913) (2267278778682786015240210124759054525330017371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2267278778682786015240210124759054525330017371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2267278778682786015240210124759054525330017371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (329440670031959402854518253825538989919982913 : Int) * 2267278778682786015240210124759054525330017371 = (329440670031959402854518253825538989919982913 : Int) * 2267278778682786015240210124759054525330017371 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH4)) = q11EdgeS002G025082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082E2LogY ^ 2) 3 2 q11EdgeS002G025082E2LogH4 q11EdgeS002G025082E2LogH3 q11EdgeS002G025082E2LogH4_exact hBridge32
theorem q11EdgeS002G025082E2LogH2_exact : hsum (q11EdgeS002G025082E2LogY ^ 2) 2 4 = q11EdgeS002G025082E2LogH2 := by
  have hBridge1 : q11EdgeS002G025082E2LogY = N3.frac (-17619299931) (119819653541) := rfl
  have hInt2 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17619299931 : Int) * (-17619299931 : Int) * (14356749374685273838681 : Int) = (310439730058536604761 : Int) * 119819653541 * 119819653541 := rfl
  have hBridge6 : (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) = N3.frac (310439730058536604761) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E2LogY ^ 2) = (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) := pow_two q11EdgeS002G025082E2LogY
  have hBridge8 : (q11EdgeS002G025082E2LogY ^ 2) = N3.frac (310439730058536604761) (14356749374685273838681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E2LogH2 = N3.frac (33062110551466404034338651877747202024574661595383834570152353971616) (162753765940456397504518816868711902589311366246492305530907908638255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082E2LogH3 = N3.frac (329440670031959402854518253825538989919982913) (2267278778682786015240210124759054525330017371) := rfl
  have hInt19 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2267278778682786015240210124759054525330017371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32550753188091279500903763373742380517862273249298461106181581727651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (310439730058536604761 : Int) * (329440670031959402854518253825538989919982913 : Int) * (32550753188091279500903763373742380517862273249298461106181581727651 : Int) = (102271472675024906686977700800964301342477669217074692794154448793 : Int) * 14356749374685273838681 * 2267278778682786015240210124759054525330017371 := rfl
  have hBridge23 : ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH3) = N3.frac (102271472675024906686977700800964301342477669217074692794154448793) (32550753188091279500903763373742380517862273249298461106181581727651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32550753188091279500903763373742380517862273249298461106181581727651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162753765940456397504518816868711902589311366246492305530907908638255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32550753188091279500903763373742380517862273249298461106181581727651 + (102271472675024906686977700800964301342477669217074692794154448793 : Int) * 5) * (162753765940456397504518816868711902589311366246492305530907908638255 : Int) = (33062110551466404034338651877747202024574661595383834570152353971616 : Int) * 5 * 32550753188091279500903763373742380517862273249298461106181581727651 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH3)) = N3.frac (33062110551466404034338651877747202024574661595383834570152353971616) (162753765940456397504518816868711902589311366246492305530907908638255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162753765940456397504518816868711902589311366246492305530907908638255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162753765940456397504518816868711902589311366246492305530907908638255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33062110551466404034338651877747202024574661595383834570152353971616 : Int) * 162753765940456397504518816868711902589311366246492305530907908638255 = (33062110551466404034338651877747202024574661595383834570152353971616 : Int) * 162753765940456397504518816868711902589311366246492305530907908638255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH3)) = q11EdgeS002G025082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082E2LogY ^ 2) 2 3 q11EdgeS002G025082E2LogH3 q11EdgeS002G025082E2LogH2 q11EdgeS002G025082E2LogH3_exact hBridge32
theorem q11EdgeS002G025082E2LogH1_exact : hsum (q11EdgeS002G025082E2LogY ^ 2) 1 5 = q11EdgeS002G025082E2LogH1 := by
  have hBridge1 : q11EdgeS002G025082E2LogY = N3.frac (-17619299931) (119819653541) := rfl
  have hInt2 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17619299931 : Int) * (-17619299931 : Int) * (14356749374685273838681 : Int) = (310439730058536604761 : Int) * 119819653541 * 119819653541 := rfl
  have hBridge6 : (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) = N3.frac (310439730058536604761) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E2LogY ^ 2) = (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) := pow_two q11EdgeS002G025082E2LogY
  have hBridge8 : (q11EdgeS002G025082E2LogY ^ 2) = N3.frac (310439730058536604761) (14356749374685273838681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E2LogH1 = N3.frac (2367406405417608979904321271224385842190136607641160898990558547812815360073019406468732983) (7009845082179962412279303707538378859094590795024996441544271994969235441838025929766024965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082E2LogH2 = N3.frac (33062110551466404034338651877747202024574661595383834570152353971616) (162753765940456397504518816868711902589311366246492305530907908638255) := rfl
  have hInt19 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162753765940456397504518816868711902589311366246492305530907908638255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2336615027393320804093101235846126286364863598341665480514757331656411813946008643255341655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (310439730058536604761 : Int) * (33062110551466404034338651877747202024574661595383834570152353971616 : Int) * (2336615027393320804093101235846126286364863598341665480514757331656411813946008643255341655 : Int) = (10263792674762725270406678459419851941757669766498472825267072052134515375670254404463776 : Int) * 14356749374685273838681 * 162753765940456397504518816868711902589311366246492305530907908638255 := rfl
  have hBridge23 : ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH2) = N3.frac (10263792674762725270406678459419851941757669766498472825267072052134515375670254404463776) (2336615027393320804093101235846126286364863598341665480514757331656411813946008643255341655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2336615027393320804093101235846126286364863598341665480514757331656411813946008643255341655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7009845082179962412279303707538378859094590795024996441544271994969235441838025929766024965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2336615027393320804093101235846126286364863598341665480514757331656411813946008643255341655 + (10263792674762725270406678459419851941757669766498472825267072052134515375670254404463776 : Int) * 3) * (7009845082179962412279303707538378859094590795024996441544271994969235441838025929766024965 : Int) = (2367406405417608979904321271224385842190136607641160898990558547812815360073019406468732983 : Int) * 3 * 2336615027393320804093101235846126286364863598341665480514757331656411813946008643255341655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH2)) = N3.frac (2367406405417608979904321271224385842190136607641160898990558547812815360073019406468732983) (7009845082179962412279303707538378859094590795024996441544271994969235441838025929766024965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7009845082179962412279303707538378859094590795024996441544271994969235441838025929766024965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7009845082179962412279303707538378859094590795024996441544271994969235441838025929766024965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2367406405417608979904321271224385842190136607641160898990558547812815360073019406468732983 : Int) * 7009845082179962412279303707538378859094590795024996441544271994969235441838025929766024965 = (2367406405417608979904321271224385842190136607641160898990558547812815360073019406468732983 : Int) * 7009845082179962412279303707538378859094590795024996441544271994969235441838025929766024965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH2)) = q11EdgeS002G025082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082E2LogY ^ 2) 1 4 q11EdgeS002G025082E2LogH2 q11EdgeS002G025082E2LogH1 q11EdgeS002G025082E2LogH2_exact hBridge32
theorem q11EdgeS002G025082E2LogH0_exact : hsum (q11EdgeS002G025082E2LogY ^ 2) 0 6 = q11EdgeS002G025082E2LogH0 := by
  have hBridge1 : q11EdgeS002G025082E2LogY = N3.frac (-17619299931) (119819653541) := rfl
  have hInt2 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17619299931 : Int) * (-17619299931 : Int) * (14356749374685273838681 : Int) = (310439730058536604761 : Int) * 119819653541 * 119819653541 := rfl
  have hBridge6 : (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) = N3.frac (310439730058536604761) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E2LogY ^ 2) = (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) := pow_two q11EdgeS002G025082E2LogY
  have hBridge8 : (q11EdgeS002G025082E2LogY ^ 2) = N3.frac (310439730058536604761) (14356749374685273838681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E2LogH0 = N3.frac (33791175335221503455962893131186296568263572138297737830088631914032443610990565295621447993213019185756781401076) (33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082E2LogH1 = N3.frac (2367406405417608979904321271224385842190136607641160898990558547812815360073019406468732983) (7009845082179962412279303707538378859094590795024996441544271994969235441838025929766024965) := rfl
  have hInt19 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7009845082179962412279303707538378859094590795024996441544271994969235441838025929766024965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (310439730058536604761 : Int) * (2367406405417608979904321271224385842190136607641160898990558547812815360073019406468732983 : Int) * (33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055 : Int) = (244979001812231000676554409092819585371651857909495357194424745397206753501623272857392652593652539776771844021 : Int) * 14356749374685273838681 * 7009845082179962412279303707538378859094590795024996441544271994969235441838025929766024965 := rfl
  have hBridge23 : ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH1) = N3.frac (244979001812231000676554409092819585371651857909495357194424745397206753501623272857392652593652539776771844021) (33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055 + (244979001812231000676554409092819585371651857909495357194424745397206753501623272857392652593652539776771844021 : Int) * 1) * (33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055 : Int) = (33791175335221503455962893131186296568263572138297737830088631914032443610990565295621447993213019185756781401076 : Int) * 1 * 33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH1)) = N3.frac (33791175335221503455962893131186296568263572138297737830088631914032443610990565295621447993213019185756781401076) (33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33791175335221503455962893131186296568263572138297737830088631914032443610990565295621447993213019185756781401076 : Int) * 33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055 = (33791175335221503455962893131186296568263572138297737830088631914032443610990565295621447993213019185756781401076 : Int) * 33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082E2LogY ^ 2) * q11EdgeS002G025082E2LogH1)) = q11EdgeS002G025082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082E2LogY ^ 2) 0 5 q11EdgeS002G025082E2LogH1 q11EdgeS002G025082E2LogH0 q11EdgeS002G025082E2LogH1_exact hBridge32
theorem q11EdgeS002G025082E2LogP0_exact : (q11EdgeS002G025082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082E2LogP0 := by
  have hBridge1 : q11EdgeS002G025082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082E2LogP1_exact : (q11EdgeS002G025082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082E2LogP1 := by
  have hBridge1 : q11EdgeS002G025082E2LogP1 = N3.frac (310439730058536604761) (14356749374685273838681) := rfl
  have hBridge2 : q11EdgeS002G025082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082E2LogY = N3.frac (-17619299931) (119819653541) := rfl
  have hInt4 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17619299931 : Int) * (-17619299931 : Int) * (14356749374685273838681 : Int) = (310439730058536604761 : Int) * 119819653541 * 119819653541 := rfl
  have hBridge8 : (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) = N3.frac (310439730058536604761) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E2LogY ^ 2) = (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) := pow_two q11EdgeS002G025082E2LogY
  have hBridge10 : (q11EdgeS002G025082E2LogY ^ 2) = N3.frac (310439730058536604761) (14356749374685273838681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (310439730058536604761 : Int) * (14356749374685273838681 : Int) = (310439730058536604761 : Int) * 1 * 14356749374685273838681 := rfl
  have hBridge15 : (q11EdgeS002G025082E2LogP0 * (q11EdgeS002G025082E2LogY ^ 2)) = N3.frac (310439730058536604761) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310439730058536604761 : Int) * 14356749374685273838681 = (310439730058536604761 : Int) * 14356749374685273838681 := rfl
  have hBridge19 : (q11EdgeS002G025082E2LogP0 * (q11EdgeS002G025082E2LogY ^ 2)) = q11EdgeS002G025082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E2LogY ^ 2) 0 q11EdgeS002G025082E2LogP0 q11EdgeS002G025082E2LogP1 q11EdgeS002G025082E2LogP0_exact hBridge19
theorem q11EdgeS002G025082E2LogP2_exact : (q11EdgeS002G025082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082E2LogP2 := by
  have hBridge1 : q11EdgeS002G025082E2LogP2 = N3.frac (96372825998817075557669643156945527867121) (206116252607526001385473647705368593211819761) := rfl
  have hBridge2 : q11EdgeS002G025082E2LogP1 = N3.frac (310439730058536604761) (14356749374685273838681) := rfl
  have hBridge3 : q11EdgeS002G025082E2LogY = N3.frac (-17619299931) (119819653541) := rfl
  have hInt4 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17619299931 : Int) * (-17619299931 : Int) * (14356749374685273838681 : Int) = (310439730058536604761 : Int) * 119819653541 * 119819653541 := rfl
  have hBridge8 : (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) = N3.frac (310439730058536604761) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E2LogY ^ 2) = (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) := pow_two q11EdgeS002G025082E2LogY
  have hBridge10 : (q11EdgeS002G025082E2LogY ^ 2) = N3.frac (310439730058536604761) (14356749374685273838681) := hBridge9.trans hBridge8
  have hInt11 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206116252607526001385473647705368593211819761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310439730058536604761 : Int) * (310439730058536604761 : Int) * (206116252607526001385473647705368593211819761 : Int) = (96372825998817075557669643156945527867121 : Int) * 14356749374685273838681 * 14356749374685273838681 := rfl
  have hBridge15 : (q11EdgeS002G025082E2LogP1 * (q11EdgeS002G025082E2LogY ^ 2)) = N3.frac (96372825998817075557669643156945527867121) (206116252607526001385473647705368593211819761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (206116252607526001385473647705368593211819761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (206116252607526001385473647705368593211819761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96372825998817075557669643156945527867121 : Int) * 206116252607526001385473647705368593211819761 = (96372825998817075557669643156945527867121 : Int) * 206116252607526001385473647705368593211819761 := rfl
  have hBridge19 : (q11EdgeS002G025082E2LogP1 * (q11EdgeS002G025082E2LogY ^ 2)) = q11EdgeS002G025082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E2LogY ^ 2) 1 q11EdgeS002G025082E2LogP1 q11EdgeS002G025082E2LogP2 q11EdgeS002G025082E2LogP1_exact hBridge19
theorem q11EdgeS002G025082E2LogP3_exact : (q11EdgeS002G025082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082E2LogP3 := by
  have hBridge1 : q11EdgeS002G025082E2LogP3 = N3.frac (29917954088051091280705943656295698859462547774094173303963081) (2959159380735570863718523943067489137987479386299860100561961975241) := rfl
  have hBridge2 : q11EdgeS002G025082E2LogP2 = N3.frac (96372825998817075557669643156945527867121) (206116252607526001385473647705368593211819761) := rfl
  have hBridge3 : q11EdgeS002G025082E2LogY = N3.frac (-17619299931) (119819653541) := rfl
  have hInt4 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17619299931 : Int) * (-17619299931 : Int) * (14356749374685273838681 : Int) = (310439730058536604761 : Int) * 119819653541 * 119819653541 := rfl
  have hBridge8 : (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) = N3.frac (310439730058536604761) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E2LogY ^ 2) = (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) := pow_two q11EdgeS002G025082E2LogY
  have hBridge10 : (q11EdgeS002G025082E2LogY ^ 2) = N3.frac (310439730058536604761) (14356749374685273838681) := hBridge9.trans hBridge8
  have hInt11 : (206116252607526001385473647705368593211819761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2959159380735570863718523943067489137987479386299860100561961975241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96372825998817075557669643156945527867121 : Int) * (310439730058536604761 : Int) * (2959159380735570863718523943067489137987479386299860100561961975241 : Int) = (29917954088051091280705943656295698859462547774094173303963081 : Int) * 206116252607526001385473647705368593211819761 * 14356749374685273838681 := rfl
  have hBridge15 : (q11EdgeS002G025082E2LogP2 * (q11EdgeS002G025082E2LogY ^ 2)) = N3.frac (29917954088051091280705943656295698859462547774094173303963081) (2959159380735570863718523943067489137987479386299860100561961975241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2959159380735570863718523943067489137987479386299860100561961975241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2959159380735570863718523943067489137987479386299860100561961975241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29917954088051091280705943656295698859462547774094173303963081 : Int) * 2959159380735570863718523943067489137987479386299860100561961975241 = (29917954088051091280705943656295698859462547774094173303963081 : Int) * 2959159380735570863718523943067489137987479386299860100561961975241 := rfl
  have hBridge19 : (q11EdgeS002G025082E2LogP2 * (q11EdgeS002G025082E2LogY ^ 2)) = q11EdgeS002G025082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E2LogY ^ 2) 2 q11EdgeS002G025082E2LogP2 q11EdgeS002G025082E2LogP3 q11EdgeS002G025082E2LogP2_exact hBridge19
theorem q11EdgeS002G025082E2LogP4_exact : (q11EdgeS002G025082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082E2LogP4 := by
  have hBridge1 : q11EdgeS002G025082E2LogP4 = N3.frac (9287721590998272457097698281129066682964977829582533798989737733095254387432828641) (42483909588969469165329113379020477933906610878939372372995587848298396617200157150097121) := rfl
  have hBridge2 : q11EdgeS002G025082E2LogP3 = N3.frac (29917954088051091280705943656295698859462547774094173303963081) (2959159380735570863718523943067489137987479386299860100561961975241) := rfl
  have hBridge3 : q11EdgeS002G025082E2LogY = N3.frac (-17619299931) (119819653541) := rfl
  have hInt4 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17619299931 : Int) * (-17619299931 : Int) * (14356749374685273838681 : Int) = (310439730058536604761 : Int) * 119819653541 * 119819653541 := rfl
  have hBridge8 : (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) = N3.frac (310439730058536604761) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E2LogY ^ 2) = (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) := pow_two q11EdgeS002G025082E2LogY
  have hBridge10 : (q11EdgeS002G025082E2LogY ^ 2) = N3.frac (310439730058536604761) (14356749374685273838681) := hBridge9.trans hBridge8
  have hInt11 : (2959159380735570863718523943067489137987479386299860100561961975241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42483909588969469165329113379020477933906610878939372372995587848298396617200157150097121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29917954088051091280705943656295698859462547774094173303963081 : Int) * (310439730058536604761 : Int) * (42483909588969469165329113379020477933906610878939372372995587848298396617200157150097121 : Int) = (9287721590998272457097698281129066682964977829582533798989737733095254387432828641 : Int) * 2959159380735570863718523943067489137987479386299860100561961975241 * 14356749374685273838681 := rfl
  have hBridge15 : (q11EdgeS002G025082E2LogP3 * (q11EdgeS002G025082E2LogY ^ 2)) = N3.frac (9287721590998272457097698281129066682964977829582533798989737733095254387432828641) (42483909588969469165329113379020477933906610878939372372995587848298396617200157150097121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42483909588969469165329113379020477933906610878939372372995587848298396617200157150097121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42483909588969469165329113379020477933906610878939372372995587848298396617200157150097121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9287721590998272457097698281129066682964977829582533798989737733095254387432828641 : Int) * 42483909588969469165329113379020477933906610878939372372995587848298396617200157150097121 = (9287721590998272457097698281129066682964977829582533798989737733095254387432828641 : Int) * 42483909588969469165329113379020477933906610878939372372995587848298396617200157150097121 := rfl
  have hBridge19 : (q11EdgeS002G025082E2LogP3 * (q11EdgeS002G025082E2LogY ^ 2)) = q11EdgeS002G025082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E2LogY ^ 2) 3 q11EdgeS002G025082E2LogP3 q11EdgeS002G025082E2LogP4 q11EdgeS002G025082E2LogP3_exact hBridge19
theorem q11EdgeS002G025082E2LogP5_exact : (q11EdgeS002G025082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082E2LogP5 := by
  have hBridge1 : q11EdgeS002G025082E2LogP5 = N3.frac (2883277783568345819950318008270091849656924558121122004089648849253288935093207731690213585594457759801) (609930842425623135550660704038063217870762186916149863143531039429731579227071673141164642556715757199636537401) := rfl
  have hBridge2 : q11EdgeS002G025082E2LogP4 = N3.frac (9287721590998272457097698281129066682964977829582533798989737733095254387432828641) (42483909588969469165329113379020477933906610878939372372995587848298396617200157150097121) := rfl
  have hBridge3 : q11EdgeS002G025082E2LogY = N3.frac (-17619299931) (119819653541) := rfl
  have hInt4 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17619299931 : Int) * (-17619299931 : Int) * (14356749374685273838681 : Int) = (310439730058536604761 : Int) * 119819653541 * 119819653541 := rfl
  have hBridge8 : (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) = N3.frac (310439730058536604761) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E2LogY ^ 2) = (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) := pow_two q11EdgeS002G025082E2LogY
  have hBridge10 : (q11EdgeS002G025082E2LogY ^ 2) = N3.frac (310439730058536604761) (14356749374685273838681) := hBridge9.trans hBridge8
  have hInt11 : (42483909588969469165329113379020477933906610878939372372995587848298396617200157150097121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (609930842425623135550660704038063217870762186916149863143531039429731579227071673141164642556715757199636537401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9287721590998272457097698281129066682964977829582533798989737733095254387432828641 : Int) * (310439730058536604761 : Int) * (609930842425623135550660704038063217870762186916149863143531039429731579227071673141164642556715757199636537401 : Int) = (2883277783568345819950318008270091849656924558121122004089648849253288935093207731690213585594457759801 : Int) * 42483909588969469165329113379020477933906610878939372372995587848298396617200157150097121 * 14356749374685273838681 := rfl
  have hBridge15 : (q11EdgeS002G025082E2LogP4 * (q11EdgeS002G025082E2LogY ^ 2)) = N3.frac (2883277783568345819950318008270091849656924558121122004089648849253288935093207731690213585594457759801) (609930842425623135550660704038063217870762186916149863143531039429731579227071673141164642556715757199636537401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (609930842425623135550660704038063217870762186916149863143531039429731579227071673141164642556715757199636537401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (609930842425623135550660704038063217870762186916149863143531039429731579227071673141164642556715757199636537401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2883277783568345819950318008270091849656924558121122004089648849253288935093207731690213585594457759801 : Int) * 609930842425623135550660704038063217870762186916149863143531039429731579227071673141164642556715757199636537401 = (2883277783568345819950318008270091849656924558121122004089648849253288935093207731690213585594457759801 : Int) * 609930842425623135550660704038063217870762186916149863143531039429731579227071673141164642556715757199636537401 := rfl
  have hBridge19 : (q11EdgeS002G025082E2LogP4 * (q11EdgeS002G025082E2LogY ^ 2)) = q11EdgeS002G025082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E2LogY ^ 2) 4 q11EdgeS002G025082E2LogP4 q11EdgeS002G025082E2LogP5 q11EdgeS002G025082E2LogP4_exact hBridge19
theorem q11EdgeS002G025082E2LogP6_exact : (q11EdgeS002G025082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082E2LogP6 := by
  have hBridge1 : q11EdgeS002G025082E2LogP6 = N3.frac (895083976814733004924917695394503314789063348394025248552180176076257718922341177432708032839894723600642710847580611012561) (8756624240595327242595808107317108234740436258758153981359367372671808484119178775680931780065225926475689712551728829816766297008081) := rfl
  have hBridge2 : q11EdgeS002G025082E2LogP5 = N3.frac (2883277783568345819950318008270091849656924558121122004089648849253288935093207731690213585594457759801) (609930842425623135550660704038063217870762186916149863143531039429731579227071673141164642556715757199636537401) := rfl
  have hBridge3 : q11EdgeS002G025082E2LogY = N3.frac (-17619299931) (119819653541) := rfl
  have hInt4 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17619299931 : Int) * (-17619299931 : Int) * (14356749374685273838681 : Int) = (310439730058536604761 : Int) * 119819653541 * 119819653541 := rfl
  have hBridge8 : (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) = N3.frac (310439730058536604761) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E2LogY ^ 2) = (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) := pow_two q11EdgeS002G025082E2LogY
  have hBridge10 : (q11EdgeS002G025082E2LogY ^ 2) = N3.frac (310439730058536604761) (14356749374685273838681) := hBridge9.trans hBridge8
  have hInt11 : (609930842425623135550660704038063217870762186916149863143531039429731579227071673141164642556715757199636537401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8756624240595327242595808107317108234740436258758153981359367372671808484119178775680931780065225926475689712551728829816766297008081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2883277783568345819950318008270091849656924558121122004089648849253288935093207731690213585594457759801 : Int) * (310439730058536604761 : Int) * (8756624240595327242595808107317108234740436258758153981359367372671808484119178775680931780065225926475689712551728829816766297008081 : Int) = (895083976814733004924917695394503314789063348394025248552180176076257718922341177432708032839894723600642710847580611012561 : Int) * 609930842425623135550660704038063217870762186916149863143531039429731579227071673141164642556715757199636537401 * 14356749374685273838681 := rfl
  have hBridge15 : (q11EdgeS002G025082E2LogP5 * (q11EdgeS002G025082E2LogY ^ 2)) = N3.frac (895083976814733004924917695394503314789063348394025248552180176076257718922341177432708032839894723600642710847580611012561) (8756624240595327242595808107317108234740436258758153981359367372671808484119178775680931780065225926475689712551728829816766297008081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8756624240595327242595808107317108234740436258758153981359367372671808484119178775680931780065225926475689712551728829816766297008081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8756624240595327242595808107317108234740436258758153981359367372671808484119178775680931780065225926475689712551728829816766297008081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (895083976814733004924917695394503314789063348394025248552180176076257718922341177432708032839894723600642710847580611012561 : Int) * 8756624240595327242595808107317108234740436258758153981359367372671808484119178775680931780065225926475689712551728829816766297008081 = (895083976814733004924917695394503314789063348394025248552180176076257718922341177432708032839894723600642710847580611012561 : Int) * 8756624240595327242595808107317108234740436258758153981359367372671808484119178775680931780065225926475689712551728829816766297008081 := rfl
  have hBridge19 : (q11EdgeS002G025082E2LogP5 * (q11EdgeS002G025082E2LogY ^ 2)) = q11EdgeS002G025082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E2LogY ^ 2) 5 q11EdgeS002G025082E2LogP5 q11EdgeS002G025082E2LogP6 q11EdgeS002G025082E2LogP5_exact hBridge19
def q11EdgeS002G025082E2LogPositive : QI := ⟨((-462492817137 : Rat) / 274877906944), ((-924985634239 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082E2LogPositive_exact : logPos q11EdgeS002G025082E2LogArgument q11EdgeS002G025082E2LogK = q11EdgeS002G025082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082E2LogArgument q11EdgeS002G025082E2LogK q11EdgeS002G025082E2LogDown q11EdgeS002G025082E2LogUp q11EdgeS002G025082E2LogY q11EdgeS002G025082E2LogH0 q11EdgeS002G025082E2LogP6 q11EdgeS002G025082E2LogPositive
    q11EdgeS002G025082E2LogDown_exact q11EdgeS002G025082E2LogUp_exact q11EdgeS002G025082E2LogY_exact q11EdgeS002G025082E2LogH0_exact q11EdgeS002G025082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082E2LogDown = N3.frac (51100176805) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G025082E2LogUp = N3.frac (817602828881) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082E2LogY = N3.frac (-17619299931) (119819653541) := rfl
  have hBridge7 : q11EdgeS002G025082E2LogH0 = N3.frac (33791175335221503455962893131186296568263572138297737830088631914032443610990565295621447993213019185756781401076) (33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055) := rfl
  have hBridge8 : q11EdgeS002G025082E2LogP6 = N3.frac (895083976814733004924917695394503314789063348394025248552180176076257718922341177432708032839894723600642710847580611012561) (8756624240595327242595808107317108234740436258758153981359367372671808484119178775680931780065225926475689712551728829816766297008081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (51100176805 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51100176804 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (119819653541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119819653540 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17619299931 : Int) * 1 < (0 : Int) * 119819653541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17619299930 rfl
  have hBridge16 : q11EdgeS002G025082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G025082E2LogY) = N3.frac (17619299931) (119819653541) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17619299931) (119819653541))
  have hInt18 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4019493622287463548949283519631613094306167872244310790072084986491752642068798624406224846101163255876175945538198972281755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17619299931 : Int) * (33791175335221503455962893131186296568263572138297737830088631914032443610990565295621447993213019185756781401076 : Int) * (4019493622287463548949283519631613094306167872244310790072084986491752642068798624406224846101163255876175945538198972281755 : Int) = (-595376853252277137711363264484871089073351893366122854607136722006796231646887457954793973228938237407906134722760450125756 : Int) * 119819653541 * 33546196333409272455286338722093476982891920280388242472894207168635236857488942022764055340619366645980009557055 := rfl
  have hBridge22 : (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogH0) = N3.frac (-595376853252277137711363264484871089073351893366122854607136722006796231646887457954793973228938237407906134722760450125756) (4019493622287463548949283519631613094306167872244310790072084986491752642068798624406224846101163255876175945538198972281755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4019493622287463548949283519631613094306167872244310790072084986491752642068798624406224846101163255876175945538198972281755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4019493622287463548949283519631613094306167872244310790072084986491752642068798624406224846101163255876175945538198972281755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-595376853252277137711363264484871089073351893366122854607136722006796231646887457954793973228938237407906134722760450125756 : Int) * (4019493622287463548949283519631613094306167872244310790072084986491752642068798624406224846101163255876175945538198972281755 : Int) = (-1190753706504554275422726528969742178146703786732245709214273444013592463293774915909587946457876474815812269445520900251512 : Int) * 1 * 4019493622287463548949283519631613094306167872244310790072084986491752642068798624406224846101163255876175945538198972281755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogH0)) = N3.frac (-1190753706504554275422726528969742178146703786732245709214273444013592463293774915909587946457876474815812269445520900251512) (4019493622287463548949283519631613094306167872244310790072084986491752642068798624406224846101163255876175945538198972281755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8756624240595327242595808107317108234740436258758153981359367372671808484119178775680931780065225926475689712551728829816766297008081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1049215682696854337791348584917654855708597172587596236955209170808475524065064401455529802247471780892207880516966027429226288220473770297264821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17619299931 : Int) * (895083976814733004924917695394503314789063348394025248552180176076257718922341177432708032839894723600642710847580611012561 : Int) * (1049215682696854337791348584917654855708597172587596236955209170808475524065064401455529802247471780892207880516966027429226288220473770297264821 : Int) = (15770753050931030833457025010645051272042215133913478022627686026239975477746623301898571400159102837584068186792430011130553867433291 : Int) * 119819653541 * 8756624240595327242595808107317108234740436258758153981359367372671808484119178775680931780065225926475689712551728829816766297008081 := rfl
  have hBridge32 : ((-q11EdgeS002G025082E2LogY) * q11EdgeS002G025082E2LogP6) = N3.frac (15770753050931030833457025010645051272042215133913478022627686026239975477746623301898571400159102837584068186792430011130553867433291) (1049215682696854337791348584917654855708597172587596236955209170808475524065064401455529802247471780892207880516966027429226288220473770297264821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (119819653541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17619299931 : Int) * (-17619299931 : Int) * (14356749374685273838681 : Int) = (310439730058536604761 : Int) * 119819653541 * 119819653541 := rfl
  have hBridge37 : (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) = N3.frac (310439730058536604761) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G025082E2LogY ^ 2) = (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogY) := pow_two q11EdgeS002G025082E2LogY
  have hBridge39 : (q11EdgeS002G025082E2LogY ^ 2) = N3.frac (310439730058536604761) (14356749374685273838681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 14356749374685273838681 - (310439730058536604761 : Int) * 1) * (14356749374685273838681 : Int) = (14046309644626737233920 : Int) * 1 * 14356749374685273838681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G025082E2LogY ^ 2)) = N3.frac (14046309644626737233920) (14356749374685273838681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1049215682696854337791348584917654855708597172587596236955209170808475524065064401455529802247471780892207880516966027429226288220473770297264821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14356749374685273838681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1026528218786401070954478424299147105623439390558205860519424692508605512810808142641348009193109883692854374711567248961562824206030434174238720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14046309644626737233920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15770753050931030833457025010645051272042215133913478022627686026239975477746623301898571400159102837584068186792430011130553867433291 : Int) * 14356749374685273838681 * (1026528218786401070954478424299147105623439390558205860519424692508605512810808142641348009193109883692854374711567248961562824206030434174238720 : Int) = (15770753050931030833457025010645051272042215133913478022627686026239975477746623301898571400159102837584068186792430011130553867433291 : Int) * 1049215682696854337791348584917654855708597172587596236955209170808475524065064401455529802247471780892207880516966027429226288220473770297264821 * (14046309644626737233920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G025082E2LogY) * q11EdgeS002G025082E2LogP6) / ((1 : Rat) - (q11EdgeS002G025082E2LogY ^ 2))) = N3.frac (15770753050931030833457025010645051272042215133913478022627686026239975477746623301898571400159102837584068186792430011130553867433291) (1026528218786401070954478424299147105623439390558205860519424692508605512810808142641348009193109883692854374711567248961562824206030434174238720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1026528218786401070954478424299147105623439390558205860519424692508605512810808142641348009193109883692854374711567248961562824206030434174238720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (513264109393200535477239212149573552811719695279102930259712346254302756405404071320674004596554941846427187355783624480781412103015217087119360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15770753050931030833457025010645051272042215133913478022627686026239975477746623301898571400159102837584068186792430011130553867433291 : Int) * (513264109393200535477239212149573552811719695279102930259712346254302756405404071320674004596554941846427187355783624480781412103015217087119360 : Int) = (15770753050931030833457025010645051272042215133913478022627686026239975477746623301898571400159102837584068186792430011130553867433291 : Int) * 1 * 1026528218786401070954478424299147105623439390558205860519424692508605512810808142641348009193109883692854374711567248961562824206030434174238720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G025082E2LogY) * q11EdgeS002G025082E2LogP6) / ((1 : Rat) - (q11EdgeS002G025082E2LogY ^ 2)))) = N3.frac (15770753050931030833457025010645051272042215133913478022627686026239975477746623301898571400159102837584068186792430011130553867433291) (513264109393200535477239212149573552811719695279102930259712346254302756405404071320674004596554941846427187355783624480781412103015217087119360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G025082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G025082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G025082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G025082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((817602828881 : Int) * 68719476736 - (51100176805 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G025082E2LogUp - q11EdgeS002G025082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817602828880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (51100176805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (817602828880 : Int) = (1 : Int) * 1099511627776 * (51100176805 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G025082E2LogUp - q11EdgeS002G025082E2LogDown) / q11EdgeS002G025082E2LogDown) = N3.frac (1) (817602828880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4019493622287463548949283519631613094306167872244310790072084986491752642068798624406224846101163255876175945538198972281755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (513264109393200535477239212149573552811719695279102930259712346254302756405404071320674004596554941846427187355783624480781412103015217087119360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1129181040665041178049926266729061816185783329614026446571367161759466064091888956905482810112420872062139812182723973857719106626633477591662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1190753706504554275422726528969742178146703786732245709214273444013592463293774915909587946457876474815812269445520900251512 : Int) * 513264109393200535477239212149573552811719695279102930259712346254302756405404071320674004596554941846427187355783624480781412103015217087119360 - (15770753050931030833457025010645051272042215133913478022627686026239975477746623301898571400159102837584068186792430011130553867433291 : Int) * 4019493622287463548949283519631613094306167872244310790072084986491752642068798624406224846101163255876175945538198972281755) * (1129181040665041178049926266729061816185783329614026446571367161759466064091888956905482810112420872062139812182723973857719106626633477591662592 : Int) = (-334513905475694775373774821415671143114753320928406536382134171861060114840381096647703247815170491447071017595269939551676516671265395771906981 : Int) * 4019493622287463548949283519631613094306167872244310790072084986491752642068798624406224846101163255876175945538198972281755 * 513264109393200535477239212149573552811719695279102930259712346254302756405404071320674004596554941846427187355783624480781412103015217087119360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082E2LogY) * q11EdgeS002G025082E2LogP6) / ((1 : Rat) - (q11EdgeS002G025082E2LogY ^ 2))))) = N3.frac (-334513905475694775373774821415671143114753320928406536382134171861060114840381096647703247815170491447071017595269939551676516671265395771906981) (1129181040665041178049926266729061816185783329614026446571367161759466064091888956905482810112420872062139812182723973857719106626633477591662592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G025082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1129181040665041178049926266729061816185783329614026446571367161759466064091888956905482810112420872062139812182723973857719106626633477591662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (538435478527565564179385312428027065365688004309666846547778683547719032331413725331059842163286624938077837077486025742396882355992068096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-334513905475694775373774821415671143114753320928406536382134171861060114840381096647703247815170491447071017595269939551676516671265395771906981 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1129181040665041178049926266729061816185783329614026446571367161759466064091888956905482810112420872062139812182723973857719106626633477591662592) * (538435478527565564179385312428027065365688004309666846547778683547719032331413725331059842163286624938077837077486025742396882355992068096000000000000000000000 : Int) = (-905938727776113159218022751462831293838425492204831767226088737475344685232039758896285954889319511466625355672546392278234252759790491142261909929305495771881 : Int) * 1129181040665041178049926266729061816185783329614026446571367161759466064091888956905482810112420872062139812182723973857719106626633477591662592 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082E2LogY) * q11EdgeS002G025082E2LogP6) / ((1 : Rat) - (q11EdgeS002G025082E2LogY ^ 2))))) + ((q11EdgeS002G025082E2LogK : Rat) * L2.hi)) = N3.frac (-905938727776113159218022751462831293838425492204831767226088737475344685232039758896285954889319511466625355672546392278234252759790491142261909929305495771881) (538435478527565564179385312428027065365688004309666846547778683547719032331413725331059842163286624938077837077486025742396882355992068096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4019493622287463548949283519631613094306167872244310790072084986491752642068798624406224846101163255876175945538198972281755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (513264109393200535477239212149573552811719695279102930259712346254302756405404071320674004596554941846427187355783624480781412103015217087119360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5645905203325205890249631333645309080928916648070132232856835808797330320459444784527414050562104360310699060913619869288595533133167387958312960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1190753706504554275422726528969742178146703786732245709214273444013592463293774915909587946457876474815812269445520900251512 : Int) * 513264109393200535477239212149573552811719695279102930259712346254302756405404071320674004596554941846427187355783624480781412103015217087119360 + (15770753050931030833457025010645051272042215133913478022627686026239975477746623301898571400159102837584068186792430011130553867433291 : Int) * 4019493622287463548949283519631613094306167872244310790072084986491752642068798624406224846101163255876175945538198972281755) * (5645905203325205890249631333645309080928916648070132232856835808797330320459444784527414050562104360310699060913619869288595533133167387958312960 : Int) = (-1672569527031517309748391428742301165339575476657103948964574342807491481624626022728090526434083886431854825549500197648949123111454793776002503 : Int) * 4019493622287463548949283519631613094306167872244310790072084986491752642068798624406224846101163255876175945538198972281755 * 513264109393200535477239212149573552811719695279102930259712346254302756405404071320674004596554941846427187355783624480781412103015217087119360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082E2LogY) * q11EdgeS002G025082E2LogP6) / ((1 : Rat) - (q11EdgeS002G025082E2LogY ^ 2))))) = N3.frac (-1672569527031517309748391428742301165339575476657103948964574342807491481624626022728090526434083886431854825549500197648949123111454793776002503) (5645905203325205890249631333645309080928916648070132232856835808797330320459444784527414050562104360310699060913619869288595533133167387958312960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5645905203325205890249631333645309080928916648070132232856835808797330320459444784527414050562104360310699060913619869288595533133167387958312960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817602828880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5645905203325205890249631333645309080928916648070132232856835808797330320459444784527414050562104360310699060913619869288595533133167387958312960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1672569527031517309748391428742301165339575476657103948964574342807491481624626022728090526434083886431854825549500197648949123111454793776002503 : Int) * 817602828880 + (1 : Int) * 5645905203325205890249631333645309080928916648070132232856835808797330320459444784527414050562104360310699060913619869288595533133167387958312960) * (5645905203325205890249631333645309080928916648070132232856835808797330320459444784527414050562104360310699060913619869288595533133167387958312960 : Int) = (-1672569527024611872286709335680889458187795655773995807035624254421323671024820150979527692884550077178723973832882175444297746429578414487008711 : Int) * 5645905203325205890249631333645309080928916648070132232856835808797330320459444784527414050562104360310699060913619869288595533133167387958312960 * 817602828880 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082E2LogY) * q11EdgeS002G025082E2LogP6) / ((1 : Rat) - (q11EdgeS002G025082E2LogY ^ 2))))) + ((q11EdgeS002G025082E2LogUp - q11EdgeS002G025082E2LogDown) / q11EdgeS002G025082E2LogDown)) = N3.frac (-1672569527024611872286709335680889458187795655773995807035624254421323671024820150979527692884550077178723973832882175444297746429578414487008711) (5645905203325205890249631333645309080928916648070132232856835808797330320459444784527414050562104360310699060913619869288595533133167387958312960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G025082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5645905203325205890249631333645309080928916648070132232856835808797330320459444784527414050562104360310699060913619869288595533133167387958312960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (538435478527565564179385312428027065365688004309666846547778683547719032331413725331059842163286624938077837077486025742396882355992068096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1672569527024611872286709335680889458187795655773995807035624254421323671024820150979527692884550077178723973832882175444297746429578414487008711 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 5645905203325205890249631333645309080928916648070132232856835808797330320459444784527414050562104360310699060913619869288595533133167387958312960) * (538435478527565564179385312428027065365688004309666846547778683547719032331413725331059842163286624938077837077486025742396882355992068096000000000000000000000 : Int) = (-905938727742366248684741751153448219157480075607911039206669597786841689965812131726049061537552804081973604893910248495169769589416974667432867011456304604439 : Int) * 5645905203325205890249631333645309080928916648070132232856835808797330320459444784527414050562104360310699060913619869288595533133167387958312960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082E2LogY) * q11EdgeS002G025082E2LogP6) / ((1 : Rat) - (q11EdgeS002G025082E2LogY ^ 2))))) + ((q11EdgeS002G025082E2LogUp - q11EdgeS002G025082E2LogDown) / q11EdgeS002G025082E2LogDown)) + ((q11EdgeS002G025082E2LogK : Rat) * L2.lo)) = N3.frac (-905938727742366248684741751153448219157480075607911039206669597786841689965812131726049061537552804081973604893910248495169769589416974667432867011456304604439) (538435478527565564179385312428027065365688004309666846547778683547719032331413725331059842163286624938077837077486025742396882355992068096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (538435478527565564179385312428027065365688004309666846547778683547719032331413725331059842163286624938077837077486025742396882355992068096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1849971268548 : Int) * 538435478527565564179385312428027065365688004309666846547778683547719032331413725331059842163286624938077837077486025742396882355992068096000000000000000000000 ≤ (-905938727776113159218022751462831293838425492204831767226088737475344685232039758896285954889319511466625355672546392278234252759790491142261909929305495771881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 457157768996700326256619013480180774512291532261429738990267807878091828113270050993812119991006293924453004687363571238701908028216871714617258676436120633344 rfl
  have hInt115 : (-905938727776113159218022751462831293838425492204831767226088737475344685232039758896285954889319511466625355672546392278234252759790491142261909929305495771881 : Int) * 1099511627776 < ((-1849971268548 : Int)+1) * 538435478527565564179385312428027065365688004309666846547778683547719032331413725331059842163286624938077837077486025742396882355992068096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81277709530865237922766298947846290853396472048237107557510875669627204218143674337247722172280331013624832390122454503694974327775196381382741323563879366655 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082E2LogY) * q11EdgeS002G025082E2LogP6) / ((1 : Rat) - (q11EdgeS002G025082E2LogY ^ 2))))) + ((q11EdgeS002G025082E2LogK : Rat) * L2.hi))) = N3.frac (-1849971268548) 1099511627776 := root129_rdn_cert (-1849971268548 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (538435478527565564179385312428027065365688004309666846547778683547719032331413725331059842163286624938077837077486025742396882355992068096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1849971268478 : Int)-1) * 538435478527565564179385312428027065365688004309666846547778683547719032331413725331059842163286624938077837077486025742396882355992068096000000000000000000000 < (-905938727742366248684741751153448219157480075607911039206669597786841689965812131726049061537552804081973604893910248495169769589416974667432867011456304604439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410230283453509270062376504736380117366575368760928144108992560907039426134934271881008012626555430703584142485640307242859262625198483015146084075591314702335 rfl
  have hInt119 : (-905938727742366248684741751153448219157480075607911039206669597786841689965812131726049061537552804081973604893910248495169769589416974667432867011456304604439 : Int) * 1099511627776 ≤ (-1849971268478 : Int) * 538435478527565564179385312428027065365688004309666846547778683547719032331413725331059842163286624938077837077486025742396882355992068096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128205195074056294117008807691646947999112635548738702438786122640679606196479453450051829536731194234493694591845718499537619730793585080853915924408685297664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082E2LogY) * q11EdgeS002G025082E2LogP6) / ((1 : Rat) - (q11EdgeS002G025082E2LogY ^ 2))))) + ((q11EdgeS002G025082E2LogUp - q11EdgeS002G025082E2LogDown) / q11EdgeS002G025082E2LogDown)) + ((q11EdgeS002G025082E2LogK : Rat) * L2.lo))) = N3.frac (-1849971268478) 1099511627776 := root129_rup_cert (-1849971268478 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G025082E2LogPositive.lo = N3.frac (-462492817137) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G025082E2LogPositive.hi = N3.frac (-924985634239) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1849971268548 : Int) * 274877906944 = (-462492817137 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082E2LogY) * q11EdgeS002G025082E2LogP6) / ((1 : Rat) - (q11EdgeS002G025082E2LogY ^ 2))))) + ((q11EdgeS002G025082E2LogK : Rat) * L2.hi))) = q11EdgeS002G025082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1849971268478 : Int) * 549755813888 = (-924985634239 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G025082E2LogY * q11EdgeS002G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082E2LogY) * q11EdgeS002G025082E2LogP6) / ((1 : Rat) - (q11EdgeS002G025082E2LogY ^ 2))))) + ((q11EdgeS002G025082E2LogUp - q11EdgeS002G025082E2LogDown) / q11EdgeS002G025082E2LogDown)) + ((q11EdgeS002G025082E2LogK : Rat) * L2.lo))) = q11EdgeS002G025082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G025082E2LogValue : QI := ⟨((-462492817137 : Rat) / 274877906944), ((-924985634239 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082E2LogValue_exact : logI q11EdgeS002G025082E2LogArgument = q11EdgeS002G025082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082E2LogArgument q11EdgeS002G025082E2LogK q11EdgeS002G025082E2LogPositive q11EdgeS002G025082E2LogValue q11EdgeS002G025082E2LogK_exact q11EdgeS002G025082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082E2LogArgument = N3.frac (4708862411667136504397386651897165794594001) (25329897560729137168116225845975250025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt7 : (0 : Int) * 25329897560729137168116225845975250025000000 < (4708862411667136504397386651897165794594001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4708862411667136504397386651897165794594000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082E2LogPositive.lo = N3.frac (-462492817137) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G025082E2LogPositive.hi = N3.frac (-924985634239) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G025082E2LogValue.lo = N3.frac (-462492817137) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G025082E2LogValue.hi = N3.frac (-924985634239) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-462492817137 : Int) * 274877906944 = (-462492817137 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G025082E2LogPositive.lo = q11EdgeS002G025082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-924985634239 : Int) * 549755813888 = (-924985634239 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G025082E2LogPositive.hi = q11EdgeS002G025082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082E2AtanMagnitude : Rat := ((1961297906541292797001 : Rat) / 928532677650000000000)
def q11EdgeS002G025082E2AtanReduced : Rat := ((928532677650000000000 : Rat) / 1961297906541292797001)
def q11EdgeS002G025082E2AtanRatio : Rat := ((-104232551241292797001 : Rat) / 4851128490732585594002)
def q11EdgeS002G025082E2AtanDown : Rat := ((-23624379833 : Rat) / 1099511627776)
def q11EdgeS002G025082E2AtanUp : Rat := ((-2953047479 : Rat) / 137438953472)
def q11EdgeS002G025082E2AtanIndex : Nat := 2
theorem q11EdgeS002G025082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082E2AtanArgument = q11EdgeS002G025082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082E2AtanArgument = N3.frac (1961297906541292797001) (928532677650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (0 : Int) * 928532677650000000000 ≤ (1961297906541292797001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1961297906541292797001 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082E2AtanMagnitude = N3.frac (1961297906541292797001) (928532677650000000000) := rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1961297906541292797001 : Int) * 928532677650000000000 = (1961297906541292797001 : Int) * 928532677650000000000 := rfl
  have hBridge11 : q11EdgeS002G025082E2AtanArgument = q11EdgeS002G025082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082E2AtanMagnitude = q11EdgeS002G025082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G025082E2AtanMagnitude = N3.frac (1961297906541292797001) (928532677650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (1 : Int) * 928532677650000000000 < (1961297906541292797001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032765228891292797000 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1961297906541292797001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1961297906541292797001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 928532677650000000000 * (1961297906541292797001 : Int) = (928532677650000000000 : Int) * 1 * (1961297906541292797001 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082E2AtanMagnitude) = N3.frac (928532677650000000000) (1961297906541292797001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082E2AtanReduced = N3.frac (928532677650000000000) (1961297906541292797001) := rfl
  have hInt14 : (1961297906541292797001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1961297906541292797001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (928532677650000000000 : Int) * 1961297906541292797001 = (928532677650000000000 : Int) * 1961297906541292797001 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082E2AtanMagnitude) = q11EdgeS002G025082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082E2AtanIndex_exact : atIdx q11EdgeS002G025082E2AtanReduced = q11EdgeS002G025082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G025082E2AtanReduced = N3.frac (928532677650000000000) (1961297906541292797001) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1961297906541292797001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1961297906541292797000 rfl
  have hInt12 : (1 : Int) * 1961297906541292797001 ≤ (928532677650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5466963514658707202999 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G025082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1961297906541292797001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1961297906541292797000 rfl
  have hInt24 : (3 : Int) * 1961297906541292797001 ≤ (928532677650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1544367701576121608997 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G025082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1961297906541292797001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1961297906541292797000 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (928532677650000000000 : Int) * 8 < (5 : Int) * 1961297906541292797001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2378228111506463985004 rfl
  have hBridge37 : q11EdgeS002G025082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G025082E2AtanIndex]
theorem q11EdgeS002G025082E2AtanRatio_exact : (q11EdgeS002G025082E2AtanReduced - (q11EdgeS002G025082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082E2AtanReduced * ((q11EdgeS002G025082E2AtanIndex : Rat) / 4)) = q11EdgeS002G025082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G025082E2AtanReduced = N3.frac (928532677650000000000) (1961297906541292797001) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G025082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G025082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G025082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1961297906541292797001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3922595813082585594002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((928532677650000000000 : Int) * 2 - (1 : Int) * 1961297906541292797001) * (3922595813082585594002 : Int) = (-104232551241292797001 : Int) * 1961297906541292797001 * 2 := rfl
  have hBridge16 : (q11EdgeS002G025082E2AtanReduced - ((q11EdgeS002G025082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-104232551241292797001) (3922595813082585594002) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1961297906541292797001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1961297906541292797001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (928532677650000000000 : Int) * (1 : Int) * (1961297906541292797001 : Int) = (464266338825000000000 : Int) * 1961297906541292797001 * 2 := rfl
  have hBridge22 : (q11EdgeS002G025082E2AtanReduced * ((q11EdgeS002G025082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (464266338825000000000) (1961297906541292797001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1961297906541292797001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1961297906541292797001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1961297906541292797001 + (464266338825000000000 : Int) * 1) * (1961297906541292797001 : Int) = (2425564245366292797001 : Int) * 1 * 1961297906541292797001 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082E2AtanReduced * ((q11EdgeS002G025082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2425564245366292797001) (1961297906541292797001) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3922595813082585594002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1961297906541292797001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4851128490732585594002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2425564245366292797001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-104232551241292797001 : Int) * 1961297906541292797001 * (4851128490732585594002 : Int) = (-104232551241292797001 : Int) * 3922595813082585594002 * (2425564245366292797001 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082E2AtanReduced - ((q11EdgeS002G025082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082E2AtanReduced * ((q11EdgeS002G025082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-104232551241292797001) (4851128490732585594002) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082E2AtanRatio = N3.frac (-104232551241292797001) (4851128490732585594002) := rfl
  have hInt35 : (4851128490732585594002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4851128490732585594002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-104232551241292797001 : Int) * 4851128490732585594002 = (-104232551241292797001 : Int) * 4851128490732585594002 := rfl
  have hBridge38 : ((q11EdgeS002G025082E2AtanReduced - ((q11EdgeS002G025082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082E2AtanReduced * ((q11EdgeS002G025082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082E2AtanDown_exact : rdn q11EdgeS002G025082E2AtanRatio = q11EdgeS002G025082E2AtanDown := by
  have hBridge1 : q11EdgeS002G025082E2AtanRatio = N3.frac (-104232551241292797001) (4851128490732585594002) := rfl
  have hInt2 : 0 < (4851128490732585594002 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-23624379833 : Int) * 4851128490732585594002 ≤ (-104232551241292797001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1195449925693733461890 rfl
  have hInt4 : (-104232551241292797001 : Int) * 1099511627776 < ((-23624379833 : Int)+1) * 4851128490732585594002 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3655678565038852132111 rfl
  have hBridge5 : (rdn q11EdgeS002G025082E2AtanRatio) = N3.frac (-23624379833) 1099511627776 := root129_rdn_cert (-23624379833 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082E2AtanDown = N3.frac (-23624379833) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-23624379833 : Int) * 1099511627776 = (-23624379833 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082E2AtanRatio) = q11EdgeS002G025082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082E2AtanUp_exact : rup q11EdgeS002G025082E2AtanRatio = q11EdgeS002G025082E2AtanUp := by
  have hBridge1 : q11EdgeS002G025082E2AtanRatio = N3.frac (-104232551241292797001) (4851128490732585594002) := rfl
  have hInt2 : 0 < (4851128490732585594002 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-23624379832 : Int)-1) * 4851128490732585594002 < (-104232551241292797001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195449925693733461889 rfl
  have hInt4 : (-104232551241292797001 : Int) * 1099511627776 ≤ (-23624379832 : Int) * 4851128490732585594002 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3655678565038852132112 rfl
  have hBridge5 : (rup q11EdgeS002G025082E2AtanRatio) = N3.frac (-23624379832) 1099511627776 := root129_rup_cert (-23624379832 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082E2AtanUp = N3.frac (-2953047479) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-23624379832 : Int) * 137438953472 = (-2953047479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082E2AtanRatio) = q11EdgeS002G025082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082E2AtanH0 : Rat := ((8946119311914807763137944495989459074790974440729620004499564085989167522878640901464712090826713636092773279999010562587893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G025082E2AtanH1 : Rat := ((2466381886286943654771347818761132876821068693839147720047478518963267766447112974437724025484806523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G025082E2AtanH2 : Rat := ((1224021398911880033212053024672353396970194903774383654313098327923609025813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G025082E2AtanH3 : Rat := ((144636728650044410546453076101448114682358232113119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G025082E2AtanH4 : Rat := ((13293161013858476207796935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G025082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082E2AtanP1 : Rat := ((558111322493857107889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G025082E2AtanP2 : Rat := ((311488248295842170969947681528487386036321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G025082E2AtanP3 : Rat := ((173845118197687406588182870227520511614355060759076972169636369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G025082E2AtanP4 : Rat := ((97024928826412223127413518066152750653618340418929797239801588642705376695131215041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G025082E2AtanP5 : Rat := ((54150711342181285109947740438394793906340345673353050975198157988454071011101819681366596929514796558449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G025082E2AtanP6 : Rat := ((30222125121167905089953567684125508461821260397871495306859905214746715681145942622624108858117530988577186671965833687504161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G025082E2AtanH6_exact : hsum (-q11EdgeS002G025082E2AtanDown ^ 2) 6 0 = q11EdgeS002G025082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G025082E2AtanDown = N3.frac (-23624379833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23624379833 : Int) * (-23624379833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (558111322493857107889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E2AtanDown ^ 2) = (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) := pow_two q11EdgeS002G025082E2AtanDown
  have hBridge8 : (q11EdgeS002G025082E2AtanDown ^ 2) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082E2AtanDown ^ 2)) = N3.frac (-558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082E2AtanH5_exact : hsum (-q11EdgeS002G025082E2AtanDown ^ 2) 5 1 = q11EdgeS002G025082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G025082E2AtanDown = N3.frac (-23624379833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23624379833 : Int) * (-23624379833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (558111322493857107889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E2AtanDown ^ 2) = (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) := pow_two q11EdgeS002G025082E2AtanDown
  have hBridge8 : (q11EdgeS002G025082E2AtanDown ^ 2) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082E2AtanDown ^ 2)) = N3.frac (-558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-558111322493857107889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH6)) = q11EdgeS002G025082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082E2AtanDown ^ 2) 5 0 q11EdgeS002G025082E2AtanH6 q11EdgeS002G025082E2AtanH5 q11EdgeS002G025082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_97e5e2897b8ddcd0 : q11EdgeS002G025082E2AtanH4 = N3.frac (13293161013858476207796935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E2AtanH4_exact : hsum (-q11EdgeS002G025082E2AtanDown ^ 2) 4 2 = q11EdgeS002G025082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G025082E2AtanDown = N3.frac (-23624379833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23624379833 : Int) * (-23624379833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (558111322493857107889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E2AtanDown ^ 2) = (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) := pow_two q11EdgeS002G025082E2AtanDown
  have hBridge8 : (q11EdgeS002G025082E2AtanDown ^ 2) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082E2AtanDown ^ 2)) = N3.frac (-558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082E2AtanH4 = N3.frac (13293161013858476207796935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97e5e2897b8ddcd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-558111322493857107889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-558111322493857107889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH5) = N3.frac (-558111322493857107889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-558111322493857107889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293161013858476207796935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH5)) = N3.frac (13293161013858476207796935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293161013858476207796935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293161013858476207796935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH5)) = q11EdgeS002G025082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082E2AtanDown ^ 2) 4 1 q11EdgeS002G025082E2AtanH5 q11EdgeS002G025082E2AtanH4 q11EdgeS002G025082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c380823d9cdfdec4 : q11EdgeS002G025082E2AtanH3 = N3.frac (144636728650044410546453076101448114682358232113119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E2AtanH3_exact : hsum (-q11EdgeS002G025082E2AtanDown ^ 2) 3 3 = q11EdgeS002G025082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G025082E2AtanDown = N3.frac (-23624379833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23624379833 : Int) * (-23624379833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (558111322493857107889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E2AtanDown ^ 2) = (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) := pow_two q11EdgeS002G025082E2AtanDown
  have hBridge8 : (q11EdgeS002G025082E2AtanDown ^ 2) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082E2AtanDown ^ 2)) = N3.frac (-558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082E2AtanH3 = N3.frac (144636728650044410546453076101448114682358232113119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c380823d9cdfdec4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082E2AtanH4 = N3.frac (13293161013858476207796935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97e5e2897b8ddcd0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-558111322493857107889 : Int) * (13293161013858476207796935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7419063673568336530246048209129180511298520215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH4) = N3.frac (-7419063673568336530246048209129180511298520215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7419063673568336530246048209129180511298520215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144636728650044410546453076101448114682358232113119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH4)) = N3.frac (144636728650044410546453076101448114682358232113119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144636728650044410546453076101448114682358232113119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144636728650044410546453076101448114682358232113119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH4)) = q11EdgeS002G025082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082E2AtanDown ^ 2) 3 2 q11EdgeS002G025082E2AtanH4 q11EdgeS002G025082E2AtanH3 q11EdgeS002G025082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_35d3b4f922ec7169 : q11EdgeS002G025082E2AtanH2 = N3.frac (1224021398911880033212053024672353396970194903774383654313098327923609025813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E2AtanH2_exact : hsum (-q11EdgeS002G025082E2AtanDown ^ 2) 2 4 = q11EdgeS002G025082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G025082E2AtanDown = N3.frac (-23624379833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23624379833 : Int) * (-23624379833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (558111322493857107889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E2AtanDown ^ 2) = (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) := pow_two q11EdgeS002G025082E2AtanDown
  have hBridge8 : (q11EdgeS002G025082E2AtanDown ^ 2) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082E2AtanDown ^ 2)) = N3.frac (-558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082E2AtanH2 = N3.frac (1224021398911880033212053024672353396970194903774383654313098327923609025813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35d3b4f922ec7169
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082E2AtanH3 = N3.frac (144636728650044410546453076101448114682358232113119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c380823d9cdfdec4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-558111322493857107889 : Int) * (144636728650044410546453076101448114682358232113119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-80723395908061437834428668497826899650287352084056733034953914435295791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH3) = N3.frac (-80723395908061437834428668497826899650287352084056733034953914435295791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-80723395908061437834428668497826899650287352084056733034953914435295791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224021398911880033212053024672353396970194903774383654313098327923609025813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH3)) = N3.frac (1224021398911880033212053024672353396970194903774383654313098327923609025813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224021398911880033212053024672353396970194903774383654313098327923609025813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224021398911880033212053024672353396970194903774383654313098327923609025813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH3)) = q11EdgeS002G025082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082E2AtanDown ^ 2) 2 3 q11EdgeS002G025082E2AtanH3 q11EdgeS002G025082E2AtanH2 q11EdgeS002G025082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9afc1fd56ca0ea62 : q11EdgeS002G025082E2AtanH1 = N3.frac (2466381886286943654771347818761132876821068693839147720047478518963267766447112974437724025484806523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E2AtanH1_exact : hsum (-q11EdgeS002G025082E2AtanDown ^ 2) 1 5 = q11EdgeS002G025082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G025082E2AtanDown = N3.frac (-23624379833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23624379833 : Int) * (-23624379833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (558111322493857107889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E2AtanDown ^ 2) = (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) := pow_two q11EdgeS002G025082E2AtanDown
  have hBridge8 : (q11EdgeS002G025082E2AtanDown ^ 2) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082E2AtanDown ^ 2)) = N3.frac (-558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082E2AtanH1 = N3.frac (2466381886286943654771347818761132876821068693839147720047478518963267766447112974437724025484806523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9afc1fd56ca0ea62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082E2AtanH2 = N3.frac (1224021398911880033212053024672353396970194903774383654313098327923609025813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35d3b4f922ec7169
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-558111322493857107889 : Int) * (1224021398911880033212053024672353396970194903774383654313098327923609025813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-683140201707490394902251864699815545055029482786229241354538071396016829526860838797184926938757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH2) = N3.frac (-683140201707490394902251864699815545055029482786229241354538071396016829526860838797184926938757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-683140201707490394902251864699815545055029482786229241354538071396016829526860838797184926938757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466381886286943654771347818761132876821068693839147720047478518963267766447112974437724025484806523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH2)) = N3.frac (2466381886286943654771347818761132876821068693839147720047478518963267766447112974437724025484806523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466381886286943654771347818761132876821068693839147720047478518963267766447112974437724025484806523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466381886286943654771347818761132876821068693839147720047478518963267766447112974437724025484806523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH2)) = q11EdgeS002G025082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082E2AtanDown ^ 2) 1 4 q11EdgeS002G025082E2AtanH2 q11EdgeS002G025082E2AtanH1 q11EdgeS002G025082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f2670af7791d0c8 : q11EdgeS002G025082E2AtanH0 = N3.frac (8946119311914807763137944495989459074790974440729620004499564085989167522878640901464712090826713636092773279999010562587893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E2AtanH0_exact : hsum (-q11EdgeS002G025082E2AtanDown ^ 2) 0 6 = q11EdgeS002G025082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G025082E2AtanDown = N3.frac (-23624379833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23624379833 : Int) * (-23624379833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (558111322493857107889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E2AtanDown ^ 2) = (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) := pow_two q11EdgeS002G025082E2AtanDown
  have hBridge8 : (q11EdgeS002G025082E2AtanDown ^ 2) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082E2AtanDown ^ 2)) = N3.frac (-558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082E2AtanH0 = N3.frac (8946119311914807763137944495989459074790974440729620004499564085989167522878640901464712090826713636092773279999010562587893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f2670af7791d0c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082E2AtanH1 = N3.frac (2466381886286943654771347818761132876821068693839147720047478518963267766447112974437724025484806523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9afc1fd56ca0ea62
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-558111322493857107889 : Int) * (2466381886286943654771347818761132876821068693839147720047478518963267766447112974437724025484806523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1376515656330500019815435000977069761456131423639467458670584424176487409713837927009058288963949832631210886559501959947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH1) = N3.frac (-1376515656330500019815435000977069761456131423639467458670584424176487409713837927009058288963949832631210886559501959947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1376515656330500019815435000977069761456131423639467458670584424176487409713837927009058288963949832631210886559501959947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946119311914807763137944495989459074790974440729620004499564085989167522878640901464712090826713636092773279999010562587893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH1)) = N3.frac (8946119311914807763137944495989459074790974440729620004499564085989167522878640901464712090826713636092773279999010562587893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946119311914807763137944495989459074790974440729620004499564085989167522878640901464712090826713636092773279999010562587893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946119311914807763137944495989459074790974440729620004499564085989167522878640901464712090826713636092773279999010562587893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082E2AtanDown ^ 2)) * q11EdgeS002G025082E2AtanH1)) = q11EdgeS002G025082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082E2AtanDown ^ 2) 0 5 q11EdgeS002G025082E2AtanH1 q11EdgeS002G025082E2AtanH0 q11EdgeS002G025082E2AtanH1_exact hBridge33
theorem q11EdgeS002G025082E2AtanP0_exact : (q11EdgeS002G025082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G025082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0273718c621e7ec7 : q11EdgeS002G025082E2AtanP1 = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E2AtanP1_exact : (q11EdgeS002G025082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G025082E2AtanP1 = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0273718c621e7ec7
  have hBridge2 : q11EdgeS002G025082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082E2AtanDown = N3.frac (-23624379833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23624379833 : Int) * (-23624379833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (558111322493857107889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E2AtanDown ^ 2) = (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) := pow_two q11EdgeS002G025082E2AtanDown
  have hBridge10 : (q11EdgeS002G025082E2AtanDown ^ 2) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (558111322493857107889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (558111322493857107889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082E2AtanP0 * (q11EdgeS002G025082E2AtanDown ^ 2)) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (558111322493857107889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (558111322493857107889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082E2AtanP0 * (q11EdgeS002G025082E2AtanDown ^ 2)) = q11EdgeS002G025082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E2AtanDown ^ 2) 0 q11EdgeS002G025082E2AtanP0 q11EdgeS002G025082E2AtanP1 q11EdgeS002G025082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_52755c79c4b890f1 : q11EdgeS002G025082E2AtanP2 = N3.frac (311488248295842170969947681528487386036321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E2AtanP2_exact : (q11EdgeS002G025082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G025082E2AtanP2 = N3.frac (311488248295842170969947681528487386036321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_52755c79c4b890f1
  have hBridge2 : q11EdgeS002G025082E2AtanP1 = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0273718c621e7ec7
  have hBridge3 : q11EdgeS002G025082E2AtanDown = N3.frac (-23624379833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23624379833 : Int) * (-23624379833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (558111322493857107889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E2AtanDown ^ 2) = (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) := pow_two q11EdgeS002G025082E2AtanDown
  have hBridge10 : (q11EdgeS002G025082E2AtanDown ^ 2) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (558111322493857107889 : Int) * (558111322493857107889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (311488248295842170969947681528487386036321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082E2AtanP1 * (q11EdgeS002G025082E2AtanDown ^ 2)) = N3.frac (311488248295842170969947681528487386036321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (311488248295842170969947681528487386036321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (311488248295842170969947681528487386036321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082E2AtanP1 * (q11EdgeS002G025082E2AtanDown ^ 2)) = q11EdgeS002G025082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E2AtanDown ^ 2) 1 q11EdgeS002G025082E2AtanP1 q11EdgeS002G025082E2AtanP2 q11EdgeS002G025082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2ce65182e86345eb : q11EdgeS002G025082E2AtanP3 = N3.frac (173845118197687406588182870227520511614355060759076972169636369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E2AtanP3_exact : (q11EdgeS002G025082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G025082E2AtanP3 = N3.frac (173845118197687406588182870227520511614355060759076972169636369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ce65182e86345eb
  have hBridge2 : q11EdgeS002G025082E2AtanP2 = N3.frac (311488248295842170969947681528487386036321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_52755c79c4b890f1
  have hBridge3 : q11EdgeS002G025082E2AtanDown = N3.frac (-23624379833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23624379833 : Int) * (-23624379833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (558111322493857107889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E2AtanDown ^ 2) = (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) := pow_two q11EdgeS002G025082E2AtanDown
  have hBridge10 : (q11EdgeS002G025082E2AtanDown ^ 2) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (311488248295842170969947681528487386036321 : Int) * (558111322493857107889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (173845118197687406588182870227520511614355060759076972169636369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082E2AtanP2 * (q11EdgeS002G025082E2AtanDown ^ 2)) = N3.frac (173845118197687406588182870227520511614355060759076972169636369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173845118197687406588182870227520511614355060759076972169636369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (173845118197687406588182870227520511614355060759076972169636369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082E2AtanP2 * (q11EdgeS002G025082E2AtanDown ^ 2)) = q11EdgeS002G025082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E2AtanDown ^ 2) 2 q11EdgeS002G025082E2AtanP2 q11EdgeS002G025082E2AtanP3 q11EdgeS002G025082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5491b1ca66f798b5 : q11EdgeS002G025082E2AtanP4 = N3.frac (97024928826412223127413518066152750653618340418929797239801588642705376695131215041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E2AtanP4_exact : (q11EdgeS002G025082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G025082E2AtanP4 = N3.frac (97024928826412223127413518066152750653618340418929797239801588642705376695131215041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5491b1ca66f798b5
  have hBridge2 : q11EdgeS002G025082E2AtanP3 = N3.frac (173845118197687406588182870227520511614355060759076972169636369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ce65182e86345eb
  have hBridge3 : q11EdgeS002G025082E2AtanDown = N3.frac (-23624379833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23624379833 : Int) * (-23624379833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (558111322493857107889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E2AtanDown ^ 2) = (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) := pow_two q11EdgeS002G025082E2AtanDown
  have hBridge10 : (q11EdgeS002G025082E2AtanDown ^ 2) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (173845118197687406588182870227520511614355060759076972169636369 : Int) * (558111322493857107889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (97024928826412223127413518066152750653618340418929797239801588642705376695131215041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082E2AtanP3 * (q11EdgeS002G025082E2AtanDown ^ 2)) = N3.frac (97024928826412223127413518066152750653618340418929797239801588642705376695131215041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97024928826412223127413518066152750653618340418929797239801588642705376695131215041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (97024928826412223127413518066152750653618340418929797239801588642705376695131215041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082E2AtanP3 * (q11EdgeS002G025082E2AtanDown ^ 2)) = q11EdgeS002G025082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E2AtanDown ^ 2) 3 q11EdgeS002G025082E2AtanP3 q11EdgeS002G025082E2AtanP4 q11EdgeS002G025082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b733e0dbb646a00d : q11EdgeS002G025082E2AtanP5 = N3.frac (54150711342181285109947740438394793906340345673353050975198157988454071011101819681366596929514796558449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E2AtanP5_exact : (q11EdgeS002G025082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G025082E2AtanP5 = N3.frac (54150711342181285109947740438394793906340345673353050975198157988454071011101819681366596929514796558449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b733e0dbb646a00d
  have hBridge2 : q11EdgeS002G025082E2AtanP4 = N3.frac (97024928826412223127413518066152750653618340418929797239801588642705376695131215041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5491b1ca66f798b5
  have hBridge3 : q11EdgeS002G025082E2AtanDown = N3.frac (-23624379833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23624379833 : Int) * (-23624379833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (558111322493857107889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E2AtanDown ^ 2) = (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) := pow_two q11EdgeS002G025082E2AtanDown
  have hBridge10 : (q11EdgeS002G025082E2AtanDown ^ 2) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97024928826412223127413518066152750653618340418929797239801588642705376695131215041 : Int) * (558111322493857107889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (54150711342181285109947740438394793906340345673353050975198157988454071011101819681366596929514796558449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082E2AtanP4 * (q11EdgeS002G025082E2AtanDown ^ 2)) = N3.frac (54150711342181285109947740438394793906340345673353050975198157988454071011101819681366596929514796558449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54150711342181285109947740438394793906340345673353050975198157988454071011101819681366596929514796558449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (54150711342181285109947740438394793906340345673353050975198157988454071011101819681366596929514796558449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082E2AtanP4 * (q11EdgeS002G025082E2AtanDown ^ 2)) = q11EdgeS002G025082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E2AtanDown ^ 2) 4 q11EdgeS002G025082E2AtanP4 q11EdgeS002G025082E2AtanP5 q11EdgeS002G025082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fbfb73b3c576b9ec : q11EdgeS002G025082E2AtanP6 = N3.frac (30222125121167905089953567684125508461821260397871495306859905214746715681145942622624108858117530988577186671965833687504161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E2AtanP6_exact : (q11EdgeS002G025082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G025082E2AtanP6 = N3.frac (30222125121167905089953567684125508461821260397871495306859905214746715681145942622624108858117530988577186671965833687504161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fbfb73b3c576b9ec
  have hBridge2 : q11EdgeS002G025082E2AtanP5 = N3.frac (54150711342181285109947740438394793906340345673353050975198157988454071011101819681366596929514796558449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b733e0dbb646a00d
  have hBridge3 : q11EdgeS002G025082E2AtanDown = N3.frac (-23624379833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23624379833 : Int) * (-23624379833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (558111322493857107889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E2AtanDown ^ 2) = (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanDown) := pow_two q11EdgeS002G025082E2AtanDown
  have hBridge10 : (q11EdgeS002G025082E2AtanDown ^ 2) = N3.frac (558111322493857107889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54150711342181285109947740438394793906340345673353050975198157988454071011101819681366596929514796558449 : Int) * (558111322493857107889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (30222125121167905089953567684125508461821260397871495306859905214746715681145942622624108858117530988577186671965833687504161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082E2AtanP5 * (q11EdgeS002G025082E2AtanDown ^ 2)) = N3.frac (30222125121167905089953567684125508461821260397871495306859905214746715681145942622624108858117530988577186671965833687504161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30222125121167905089953567684125508461821260397871495306859905214746715681145942622624108858117530988577186671965833687504161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (30222125121167905089953567684125508461821260397871495306859905214746715681145942622624108858117530988577186671965833687504161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082E2AtanP5 * (q11EdgeS002G025082E2AtanDown ^ 2)) = q11EdgeS002G025082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E2AtanDown ^ 2) 5 q11EdgeS002G025082E2AtanP5 q11EdgeS002G025082E2AtanP6 q11EdgeS002G025082E2AtanP5_exact hBridge19
def q11EdgeS002G025082E2AtanSeries : QI := ⟨((-3321529454188003337379573844287121858116237691055157381287270388796929130681456487934968987551446644811129793569911265861668512373564216764684450507855062454817 : Rat) / (45045 * 2 ^ 520)), ((-3321529454047384173925642100009402963252995792003660219578846758536741175249850776391043577053232758376634583569965014139312803630951695127334419792375564643807 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G025082E2AtanShifted : QI := ⟨((6519712694659784902748525653318354378511065348025247577082996466916173669775597223181997741493730009129413000155291241099171316245729474496420993755595532545912681665071788463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1303942538934639078244265070040082514957143980856094892011989126581928306028382470202566079038459434040017303848554430889222688406996678233300829127748041673086320103617282781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G025082E2AtanPositive : QI := ⟨((3328332056757460307750328655532997176428742581930290419565567338752595124808557860319155110501518036257318061351016187992823154684949740848119925267974947155610663842811919651 : Rat) / (859165191650390625 * 2 ^ 520)), ((16641660283800712027298167914513384933685739530853478582710585180238448411130241859264553379635681625019622276496972029690488744557265592609987873883574115362615829829705944657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G025082E2AtanValue : QI := ⟨((620471817131 : Rat) / 549755813888), ((155117954283 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_838c4cc3e8d106ec : q11EdgeS002G025082E2AtanSeries.lo = N3.frac (-3321529454188003337379573844287121858116237691055157381287270388796929130681456487934968987551446644811129793569911265861668512373564216764684450507855062454817) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85910da3cecff0b2 : q11EdgeS002G025082E2AtanSeries.hi = N3.frac (-3321529454047384173925642100009402963252995792003660219578846758536741175249850776391043577053232758376634583569965014139312803630951695127334419792375564643807) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E2AtanSeries_exact : atser q11EdgeS002G025082E2AtanRatio = q11EdgeS002G025082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082E2AtanRatio q11EdgeS002G025082E2AtanDown q11EdgeS002G025082E2AtanUp q11EdgeS002G025082E2AtanH0 q11EdgeS002G025082E2AtanP6 q11EdgeS002G025082E2AtanSeries
    q11EdgeS002G025082E2AtanDown_exact q11EdgeS002G025082E2AtanUp_exact q11EdgeS002G025082E2AtanH0_exact q11EdgeS002G025082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082E2AtanDown = N3.frac (-23624379833) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082E2AtanUp = N3.frac (-2953047479) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G025082E2AtanH0 = N3.frac (8946119311914807763137944495989459074790974440729620004499564085989167522878640901464712090826713636092773279999010562587893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f2670af7791d0c8
  have hBridge7 : q11EdgeS002G025082E2AtanP6 = N3.frac (30222125121167905089953567684125508461821260397871495306859905214746715681145942622624108858117530988577186671965833687504161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fbfb73b3c576b9ec
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-23624379833 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23624379832 rfl
  have hBridge11 : q11EdgeS002G025082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-23624379833 : Int) * (8946119311914807763137944495989459074790974440729620004499564085989167522878640901464712090826713636092773279999010562587893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-211346520656012021133547896748126726347070735267991288640052871050333567083952730219011884479677877922176213993049887394755403679161869 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanH0) = N3.frac (-211346520656012021133547896748126726347070735267991288640052871050333567083952730219011884479677877922176213993049887394755403679161869) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G025082E2AtanDown) = N3.frac (23624379833) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-23624379833) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (23624379833 : Int) * (30222125121167905089953567684125508461821260397871495306859905214746715681145942622624108858117530988577186671965833687504161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (713978963222921738413957115303255176346321034594116909852935291311553844140649065223696126847308457430295442177066027832105325231985113 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G025082E2AtanDown) * q11EdgeS002G025082E2AtanP6) = N3.frac (713978963222921738413957115303255176346321034594116909852935291311553844140649065223696126847308457430295442177066027832105325231985113) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (713978963222921738413957115303255176346321034594116909852935291311553844140649065223696126847308457430295442177066027832105325231985113 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (713978963222921738413957115303255176346321034594116909852935291311553844140649065223696126847308457430295442177066027832105325231985113 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G025082E2AtanDown) * q11EdgeS002G025082E2AtanP6) / (13 : Rat)) = N3.frac (713978963222921738413957115303255176346321034594116909852935291311553844140649065223696126847308457430295442177066027832105325231985113) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-211346520656012021133547896748126726347070735267991288640052871050333567083952730219011884479677877922176213993049887394755403679161869 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (713978963222921738413957115303255176346321034594116909852935291311553844140649065223696126847308457430295442177066027832105325231985113 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3321529454188003337379573844287121858116237691055157381287270388796929130681456487934968987551446644811129793569911265861668512373564216764684450507855062454817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanH0) - (((-q11EdgeS002G025082E2AtanDown) * q11EdgeS002G025082E2AtanP6) / (13 : Rat))) = N3.frac (-3321529454188003337379573844287121858116237691055157381287270388796929130681456487934968987551446644811129793569911265861668512373564216764684450507855062454817) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-211346520656012021133547896748126726347070735267991288640052871050333567083952730219011884479677877922176213993049887394755403679161869 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (713978963222921738413957115303255176346321034594116909852935291311553844140649065223696126847308457430295442177066027832105325231985113 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3321529454188003337374625970071987010469028968246105822915190384027191900496175646366179919411551946789129579410859418251676564959277149191807960603997405621727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanH0) + (((-q11EdgeS002G025082E2AtanDown) * q11EdgeS002G025082E2AtanP6) / (13 : Rat))) = N3.frac (-3321529454188003337374625970071987010469028968246105822915190384027191900496175646366179919411551946789129579410859418251676564959277149191807960603997405621727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-2953047479 : Int) * 1099511627776 - (-23624379833 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G025082E2AtanUp - q11EdgeS002G025082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3321529454188003337374625970071987010469028968246105822915190384027191900496175646366179919411551946789129579410859418251676564959277149191807960603997405621727 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3321529454047384173925642100009402963252995792003660219578846758536741175249850776391043577053232758376634583569965014139312803630951695127334419792375564643807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanH0) + (((-q11EdgeS002G025082E2AtanDown) * q11EdgeS002G025082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G025082E2AtanUp - q11EdgeS002G025082E2AtanDown)) = N3.frac (-3321529454047384173925642100009402963252995792003660219578846758536741175249850776391043577053232758376634583569965014139312803630951695127334419792375564643807) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G025082E2AtanSeries.lo = N3.frac (-3321529454188003337379573844287121858116237691055157381287270388796929130681456487934968987551446644811129793569911265861668512373564216764684450507855062454817) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_838c4cc3e8d106ec
  have hBridge53 : q11EdgeS002G025082E2AtanSeries.hi = N3.frac (-3321529454047384173925642100009402963252995792003660219578846758536741175249850776391043577053232758376634583569965014139312803630951695127334419792375564643807) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85910da3cecff0b2
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3321529454188003337379573844287121858116237691055157381287270388796929130681456487934968987551446644811129793569911265861668512373564216764684450507855062454817 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3321529454188003337379573844287121858116237691055157381287270388796929130681456487934968987551446644811129793569911265861668512373564216764684450507855062454817 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanH0) - (((-q11EdgeS002G025082E2AtanDown) * q11EdgeS002G025082E2AtanP6) / (13 : Rat))) = q11EdgeS002G025082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3321529454047384173925642100009402963252995792003660219578846758536741175249850776391043577053232758376634583569965014139312803630951695127334419792375564643807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3321529454047384173925642100009402963252995792003660219578846758536741175249850776391043577053232758376634583569965014139312803630951695127334419792375564643807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G025082E2AtanDown * q11EdgeS002G025082E2AtanH0) + (((-q11EdgeS002G025082E2AtanDown) * q11EdgeS002G025082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G025082E2AtanUp - q11EdgeS002G025082E2AtanDown)) = q11EdgeS002G025082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_267fc70c9c52c89c : q11EdgeS002G025082E2AtanShifted.lo = N3.frac (6519712694659784902748525653318354378511065348025247577082996466916173669775597223181997741493730009129413000155291241099171316245729474496420993755595532545912681665071788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfb6e834235d1575 : q11EdgeS002G025082E2AtanShifted.hi = N3.frac (1303942538934639078244265070040082514957143980856094892011989126581928306028382470202566079038459434040017303848554430889222688406996678233300829127748041673086320103617282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E2AtanShifted_exact : atanS q11EdgeS002G025082E2AtanReduced = q11EdgeS002G025082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082E2AtanReduced q11EdgeS002G025082E2AtanRatio q11EdgeS002G025082E2AtanIndex q11EdgeS002G025082E2AtanSeries q11EdgeS002G025082E2AtanShifted
    q11EdgeS002G025082E2AtanIndex_exact q11EdgeS002G025082E2AtanRatio_exact q11EdgeS002G025082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G025082E2AtanSeries.lo = N3.frac (-3321529454188003337379573844287121858116237691055157381287270388796929130681456487934968987551446644811129793569911265861668512373564216764684450507855062454817) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_838c4cc3e8d106ec
  have hBridge9 : q11EdgeS002G025082E2AtanSeries.hi = N3.frac (-3321529454047384173925642100009402963252995792003660219578846758536741175249850776391043577053232758376634583569965014139312803630951695127334419792375564643807) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85910da3cecff0b2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3321529454188003337379573844287121858116237691055157381287270388796929130681456487934968987551446644811129793569911265861668512373564216764684450507855062454817 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6519712694659784902748525653318354378511065348025247577082996466916173669775597223181997741493730009129413000155291241099171316245729474496420993755595532545912681665071788463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G025082E2AtanSeries.lo) = N3.frac (6519712694659784902748525653318354378511065348025247577082996466916173669775597223181997741493730009129413000155291241099171316245729474496420993755595532545912681665071788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3321529454047384173925642100009402963252995792003660219578846758536741175249850776391043577053232758376634583569965014139312803630951695127334419792375564643807 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1303942538934639078244265070040082514957143980856094892011989126581928306028382470202566079038459434040017303848554430889222688406996678233300829127748041673086320103617282781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G025082E2AtanSeries.hi) = N3.frac (1303942538934639078244265070040082514957143980856094892011989126581928306028382470202566079038459434040017303848554430889222688406996678233300829127748041673086320103617282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G025082E2AtanShifted.lo = N3.frac (6519712694659784902748525653318354378511065348025247577082996466916173669775597223181997741493730009129413000155291241099171316245729474496420993755595532545912681665071788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_267fc70c9c52c89c
  have hBridge21 : q11EdgeS002G025082E2AtanShifted.hi = N3.frac (1303942538934639078244265070040082514957143980856094892011989126581928306028382470202566079038459434040017303848554430889222688406996678233300829127748041673086320103617282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfb6e834235d1575
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6519712694659784902748525653318354378511065348025247577082996466916173669775597223181997741493730009129413000155291241099171316245729474496420993755595532545912681665071788463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6519712694659784902748525653318354378511065348025247577082996466916173669775597223181997741493730009129413000155291241099171316245729474496420993755595532545912681665071788463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G025082E2AtanSeries.lo) = q11EdgeS002G025082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1303942538934639078244265070040082514957143980856094892011989126581928306028382470202566079038459434040017303848554430889222688406996678233300829127748041673086320103617282781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1303942538934639078244265070040082514957143980856094892011989126581928306028382470202566079038459434040017303848554430889222688406996678233300829127748041673086320103617282781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G025082E2AtanSeries.hi) = q11EdgeS002G025082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G025082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e8fb0521254d95c2 : q11EdgeS002G025082E2AtanPositive.lo = N3.frac (3328332056757460307750328655532997176428742581930290419565567338752595124808557860319155110501518036257318061351016187992823154684949740848119925267974947155610663842811919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2c9540cd08326e6 : q11EdgeS002G025082E2AtanPositive.hi = N3.frac (16641660283800712027298167914513384933685739530853478582710585180238448411130241859264553379635681625019622276496972029690488744557265592609987873883574115362615829829705944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E2AtanPositive_exact : atanP q11EdgeS002G025082E2AtanMagnitude = q11EdgeS002G025082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082E2AtanMagnitude q11EdgeS002G025082E2AtanReduced q11EdgeS002G025082E2AtanShifted q11EdgeS002G025082E2AtanPositive
    q11EdgeS002G025082E2AtanReduced_exact q11EdgeS002G025082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082E2AtanMagnitude = N3.frac (1961297906541292797001) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (1 : Int) * 928532677650000000000 < (1961297906541292797001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032765228891292797000 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G025082E2AtanShifted.lo = N3.frac (6519712694659784902748525653318354378511065348025247577082996466916173669775597223181997741493730009129413000155291241099171316245729474496420993755595532545912681665071788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_267fc70c9c52c89c
  have hBridge24 : q11EdgeS002G025082E2AtanShifted.hi = N3.frac (1303942538934639078244265070040082514957143980856094892011989126581928306028382470202566079038459434040017303848554430889222688406996678233300829127748041673086320103617282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfb6e834235d1575
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1303942538934639078244265070040082514957143980856094892011989126581928306028382470202566079038459434040017303848554430889222688406996678233300829127748041673086320103617282781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3328332056757460307750328655532997176428742581930290419565567338752595124808557860319155110501518036257318061351016187992823154684949740848119925267974947155610663842811919651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082E2AtanShifted.hi) = N3.frac (3328332056757460307750328655532997176428742581930290419565567338752595124808557860319155110501518036257318061351016187992823154684949740848119925267974947155610663842811919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6519712694659784902748525653318354378511065348025247577082996466916173669775597223181997741493730009129413000155291241099171316245729474496420993755595532545912681665071788463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16641660283800712027298167914513384933685739530853478582710585180238448411130241859264553379635681625019622276496972029690488744557265592609987873883574115362615829829705944657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082E2AtanShifted.lo) = N3.frac (16641660283800712027298167914513384933685739530853478582710585180238448411130241859264553379635681625019622276496972029690488744557265592609987873883574115362615829829705944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082E2AtanPositive.lo = N3.frac (3328332056757460307750328655532997176428742581930290419565567338752595124808557860319155110501518036257318061351016187992823154684949740848119925267974947155610663842811919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8fb0521254d95c2
  have hBridge46 : q11EdgeS002G025082E2AtanPositive.hi = N3.frac (16641660283800712027298167914513384933685739530853478582710585180238448411130241859264553379635681625019622276496972029690488744557265592609987873883574115362615829829705944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2c9540cd08326e6
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3328332056757460307750328655532997176428742581930290419565567338752595124808557860319155110501518036257318061351016187992823154684949740848119925267974947155610663842811919651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3328332056757460307750328655532997176428742581930290419565567338752595124808557860319155110501518036257318061351016187992823154684949740848119925267974947155610663842811919651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082E2AtanShifted.hi) = q11EdgeS002G025082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16641660283800712027298167914513384933685739530853478582710585180238448411130241859264553379635681625019622276496972029690488744557265592609987873883574115362615829829705944657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16641660283800712027298167914513384933685739530853478582710585180238448411130241859264553379635681625019622276496972029690488744557265592609987873883574115362615829829705944657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082E2AtanShifted.lo) = q11EdgeS002G025082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082E2AtanValue_exact : atanI q11EdgeS002G025082E2AtanArgument = q11EdgeS002G025082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082E2AtanArgument q11EdgeS002G025082E2AtanMagnitude q11EdgeS002G025082E2AtanPositive q11EdgeS002G025082E2AtanValue
    q11EdgeS002G025082E2AtanMagnitude_exact q11EdgeS002G025082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082E2AtanArgument = N3.frac (1961297906541292797001) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (0 : Int) * 928532677650000000000 ≤ (1961297906541292797001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1961297906541292797001 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082E2AtanPositive.lo = N3.frac (3328332056757460307750328655532997176428742581930290419565567338752595124808557860319155110501518036257318061351016187992823154684949740848119925267974947155610663842811919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8fb0521254d95c2
  have hBridge10 : q11EdgeS002G025082E2AtanPositive.hi = N3.frac (16641660283800712027298167914513384933685739530853478582710585180238448411130241859264553379635681625019622276496972029690488744557265592609987873883574115362615829829705944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2c9540cd08326e6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1240943634262 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3328332056757460307750328655532997176428742581930290419565567338752595124808557860319155110501518036257318061351016187992823154684949740848119925267974947155610663842811919651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1285487832592329235383487343281409411488769876263839494497421985109667102367761491298988791213077093356002647326642255579745646585325149686837006817880912314081172486331826176 rfl
  have hInt13 : (3328332056757460307750328655532997176428742581930290419565567338752595124808557860319155110501518036257318061351016187992823154684949740848119925267974947155610663842811919651 : Int) * 1099511627776 < ((1240943634262 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1663509766061304975311395254590574664743202943016357574348075208408139834813209815195349234963329961821231166403876612392458179836863000914906663687387926085918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS002G025082E2AtanPositive.lo) = N3.frac (1240943634262) 1099511627776 := root129_rdn_cert (1240943634262 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1240943634264 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16641660283800712027298167914513384933685739530853478582710585180238448411130241859264553379635681625019622276496972029690488744557265592609987873883574115362615829829705944657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6427439260754182892313535427635339828049479428212456993707029187675736573506371482127408380267245221648094809535432864440811235652239421522405221386689057405000089241839992831 rfl
  have hInt17 : (16641660283800712027298167914513384933685739530853478582710585180238448411130241859264553379635681625019622276496972029690488744557265592609987873883574115362615829829705944657 : Int) * 1099511627776 ≤ (1240943634264 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8317548732513988161160877561724580553110384668188528350520456779913298112398485050344281750614790054238074259117161475420207896458701331486313131139655134594999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS002G025082E2AtanPositive.hi) = N3.frac (1240943634264) 1099511627776 := root129_rup_cert (1240943634264 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082E2AtanValue.lo = N3.frac (620471817131) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G025082E2AtanValue.hi = N3.frac (155117954283) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1240943634262 : Int) * 549755813888 = (620471817131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082E2AtanPositive.lo) = q11EdgeS002G025082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1240943634264 : Int) * 137438953472 = (155117954283 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082E2AtanPositive.hi) = q11EdgeS002G025082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082E2 : EV := ⟨⟨((-279997199441 : Rat) / 549755813888), ((-559994398867 : Rat) / 1099511627776)⟩, ⟨((-462492817137 : Rat) / 549755813888), ((-924985634239 : Rat) / 1099511627776)⟩, ⟨((620471817131 : Rat) / 549755813888), ((155117954283 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G025082E2AtU_exact : edge q11EdgeS002G025082E2U q11EdgeS002G025082Y = q11EdgeS002G025082E2 := by
  refine q11Edge082_exact q11EdgeS002G025082E2U q11EdgeS002G025082Y q11EdgeS002G025082E2LogArgument q11EdgeS002G025082E2AtanArgument q11EdgeS002G025082E2LogValue q11EdgeS002G025082E2AtanValue q11EdgeS002G025082E2
    q11EdgeS002G025082E2LogArgument_exact q11EdgeS002G025082E2AtanArgument_exact q11EdgeS002G025082E2LogValue_exact q11EdgeS002G025082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082E2U = N3.frac (1961297906541292797001) (5032881635875131245000) := rfl
  have hBridge5 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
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
  have hInt17 : 0 < (5032881635875131245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032881635875131244999 rfl
  have hInt18 : (0 : Int) * 5032881635875131245000 ≤ (1961297906541292797001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1961297906541292797001 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082E2LogValue.lo = N3.frac (-462492817137) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G025082E2LogValue.hi = N3.frac (-924985634239) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-462492817137 : Int) * (549755813888 : Int) = (-462492817137 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E2LogValue.lo) = N3.frac (-462492817137) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-924985634239 : Int) * (1099511627776 : Int) = (-924985634239 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E2LogValue.hi) = N3.frac (-924985634239) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082E2AtanValue.lo = N3.frac (620471817131) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G025082E2AtanValue.hi = N3.frac (155117954283) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-462492817137 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1012248631025 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1012248631025) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110674237597300065469351749222400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1961297906541292797001 : Int) * (-1012248631025 : Int) * (110674237597300065469351749222400 : Int) = (-79412844837144881055918219022241 : Int) * 5032881635875131245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E2LogValue.lo) - (1 : Rat))) = N3.frac (-79412844837144881055918219022241) (110674237597300065469351749222400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (18878656795390977324875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (620471817131 : Int) * (18878656795390977324875776 : Int) = (3931006807908082497421875 : Int) * 4395529812991381 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082E2AtanValue.lo) = N3.frac (3931006807908082497421875) (18878656795390977324875776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110674237597300065469351749222400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (18878656795390977324875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (411428392555018830741084569600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-79412844837144881055918219022241 : Int) * 18878656795390977324875776 + (3931006807908082497421875 : Int) * 110674237597300065469351749222400) * (411428392555018830741084569600 : Int) = (-209545392291689733171123490789 : Int) * 110674237597300065469351749222400 * 18878656795390977324875776 := rfl
  have hBridge57 : ((q11EdgeS002G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082E2AtanValue.lo)) = N3.frac (-209545392291689733171123490789) (411428392555018830741084569600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-924985634239 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2024497262015 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2024497262015) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1106742375973000654693517492224000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1961297906541292797001 : Int) * (-2024497262015 : Int) * (1106742375973000654693517492224000 : Int) = (-794128448357719725213393140643403 : Int) * 5032881635875131245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E2LogValue.hi) - (1 : Rat))) = N3.frac (-794128448357719725213393140643403) (1106742375973000654693517492224000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4719664198847744331218944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (155117954283 : Int) * (4719664198847744331218944 : Int) = (982751701978604502421875 : Int) * 4395529812991381 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082E2AtanValue.hi) = N3.frac (982751701978604502421875) (4719664198847744331218944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1106742375973000654693517492224000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4719664198847744331218944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1106742375973000654693517492224000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-794128448357719725213393140643403 : Int) * 4719664198847744331218944 + (982751701978604502421875 : Int) * 1106742375973000654693517492224000) * (1106742375973000654693517492224000 : Int) = (-563677105250544883813473140643403 : Int) * 1106742375973000654693517492224000 * 4719664198847744331218944 := rfl
  have hBridge77 : ((q11EdgeS002G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082E2AtanValue.hi)) = N3.frac (-563677105250544883813473140643403) (1106742375973000654693517492224000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (411428392555018830741084569600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-559994398882 : Int) * 411428392555018830741084569600 ≤ (-209545392291689733171123490789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239032716515064417752958631936 rfl
  have hInt80 : (-209545392291689733171123490789 : Int) * 1099511627776 < ((-559994398882 : Int)+1) * 411428392555018830741084569600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172395676039954412988125937663 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082E2AtanValue.lo))) = N3.frac (-559994398882) 1099511627776 := root129_rdn_cert (-559994398882 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1106742375973000654693517492224000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-559994398867 : Int)-1) * 1106742375973000654693517492224000 < (-563677105250544883813473140643403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652266710566123605538727916470271 rfl
  have hInt84 : (-563677105250544883813473140643403 : Int) * 1099511627776 ≤ (-559994398867 : Int) * 1106742375973000654693517492224000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454475665406877049154789575753728 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082E2AtanValue.hi))) = N3.frac (-559994398867) 1099511627776 := root129_rup_cert (-559994398867 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082E2.g.lo = N3.frac (-279997199441) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-559994398882 : Int) * 549755813888 = (-279997199441 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082E2AtanValue.lo))) = q11EdgeS002G025082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082E2.g.hi = N3.frac (-559994398867) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-559994398867 : Int) * 1099511627776 = (-559994398867 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082E2AtanValue.hi))) = q11EdgeS002G025082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082E2.l.lo = N3.frac (-462492817137) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-462492817137 : Int) * 549755813888 = (-462492817137 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E2LogValue.lo) = q11EdgeS002G025082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082E2.l.hi = N3.frac (-924985634239) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-924985634239 : Int) * 1099511627776 = (-924985634239 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E2LogValue.hi) = q11EdgeS002G025082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082E2.a.lo = N3.frac (620471817131) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (620471817131 : Int) * 549755813888 = (620471817131 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G025082E2AtanValue.lo = q11EdgeS002G025082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082E2.a.hi = N3.frac (155117954283) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (155117954283 : Int) * 137438953472 = (155117954283 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G025082E2AtanValue.hi = q11EdgeS002G025082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082E2_exact : edge (q11EdgeS002G025082X - 2) q11EdgeS002G025082Y = q11EdgeS002G025082E2 := by
  rw [q11EdgeS002G025082E2U_exact]
  exact q11EdgeS002G025082E2AtU_exact

end Li2Lean.P0.Q11Data
end
