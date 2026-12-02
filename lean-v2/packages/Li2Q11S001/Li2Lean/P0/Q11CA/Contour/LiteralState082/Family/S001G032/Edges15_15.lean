/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G032.Coordinates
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
def q11EdgeS001G032082E2U : Rat := ((1998688005675014971529 : Rat) / 5015492509685138605000)
def q11EdgeS001G032082E2LogArgument : Rat := ((4400975094228345471439002831078296680597841 : Rat) / 25155165114707730163477834798061346025000000)
def q11EdgeS001G032082E2AtanArgument : Rat := ((1998688005675014971529 : Rat) / 637354964050000000000)
theorem q11EdgeS001G032082E2U_exact : q11EdgeS001G032082X - 2 = q11EdgeS001G032082E2U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029673025045292181529 : Int) * 1 - (2 : Int) * 5015492509685138605000) * (5015492509685138605000 : Int) = (1998688005675014971529 : Int) * 5015492509685138605000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082X - (2 : Rat)) = N3.frac (1998688005675014971529) (5015492509685138605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G032082E2U = N3.frac (1998688005675014971529) (5015492509685138605000) := rfl
  have hInt9 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1998688005675014971529 : Int) * 5015492509685138605000 = (1998688005675014971529 : Int) * 5015492509685138605000 := rfl
  have hBridge12 : (q11EdgeS001G032082X - (2 : Rat)) = q11EdgeS001G032082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G032082E2LogArgument_exact : q11EdgeS001G032082E2U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082E2LogArgument := by
  have hBridge1 : q11EdgeS001G032082E2U = N3.frac (1998688005675014971529) (5015492509685138605000) := rfl
  have hInt2 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998688005675014971529 : Int) * (1998688005675014971529 : Int) * (25155165114707730163477834798061346025000000 : Int) = (3994753744029168679036502831078296680597841 : Int) * 5015492509685138605000 * 5015492509685138605000 := rfl
  have hBridge6 : (q11EdgeS001G032082E2U * q11EdgeS001G032082E2U) = N3.frac (3994753744029168679036502831078296680597841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E2U ^ 2) = (q11EdgeS001G032082E2U * q11EdgeS001G032082E2U) := pow_two q11EdgeS001G032082E2U
  have hBridge8 : (q11EdgeS001G032082E2U ^ 2) = N3.frac (3994753744029168679036502831078296680597841) (25155165114707730163477834798061346025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt10 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127470992810000000 : Int) * (127470992810000000 : Int) * (1006206604588309206539113391922453841 : Int) = (16248854007967071696100000000000000 : Int) * 1003098501937027721 * 1003098501937027721 := rfl
  have hBridge14 : (q11EdgeS001G032082Y * q11EdgeS001G032082Y) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G032082Y ^ 2) = (q11EdgeS001G032082Y * q11EdgeS001G032082Y) := pow_two q11EdgeS001G032082Y
  have hBridge16 : (q11EdgeS001G032082Y ^ 2) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := hBridge15.trans hBridge14
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3994753744029168679036502831078296680597841 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 25155165114707730163477834798061346025000000) * (25155165114707730163477834798061346025000000 : Int) = (4400975094228345471439002831078296680597841 : Int) * 25155165114707730163477834798061346025000000 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082E2U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (4400975094228345471439002831078296680597841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082E2LogArgument = N3.frac (4400975094228345471439002831078296680597841) (25155165114707730163477834798061346025000000) := rfl
  have hInt23 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4400975094228345471439002831078296680597841 : Int) * 25155165114707730163477834798061346025000000 = (4400975094228345471439002831078296680597841 : Int) * 25155165114707730163477834798061346025000000 := rfl
  have hBridge26 : ((q11EdgeS001G032082E2U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082E2AtanArgument_exact : q11EdgeS001G032082E2U / q11EdgeS001G032082Y = q11EdgeS001G032082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G032082E2U = N3.frac (1998688005675014971529) (5015492509685138605000) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1998688005675014971529 : Int) * 1003098501937027721 * (637354964050000000000 : Int) = (1998688005675014971529 : Int) * 5015492509685138605000 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082E2U / q11EdgeS001G032082Y) = N3.frac (1998688005675014971529) (637354964050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082E2AtanArgument = N3.frac (1998688005675014971529) (637354964050000000000) := rfl
  have hInt10 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1998688005675014971529 : Int) * 637354964050000000000 = (1998688005675014971529 : Int) * 637354964050000000000 := rfl
  have hBridge13 : (q11EdgeS001G032082E2U / q11EdgeS001G032082Y) = q11EdgeS001G032082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082E2LogK : Int := -2
def q11EdgeS001G032082E2LogDown : Rat := ((192363010443 : Rat) / 274877906944)
def q11EdgeS001G032082E2LogUp : Rat := ((769452041773 : Rat) / 1099511627776)
def q11EdgeS001G032082E2LogY : Rat := ((-82514896501 : Rat) / 467240917387)
theorem q11EdgeS001G032082E2LogK_exact : logRed q11EdgeS001G032082E2LogArgument = q11EdgeS001G032082E2LogK := by
  have hBridge1 : q11EdgeS001G032082E2LogArgument = N3.frac (4400975094228345471439002831078296680597841) (25155165114707730163477834798061346025000000) := rfl
  have hInt2 : (25155165114707730163477834798061346025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2272768817859902484126447688919429611723761 : Int) * 4400975094228345471439002831078296680597841 + (-397628038485504664233649927978706585750801 : Int) * 25155165114707730163477834798061346025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082E2LogArgument.num = (4400975094228345471439002831078296680597841 : Int) ∧ q11EdgeS001G032082E2LogArgument.den = (25155165114707730163477834798061346025000000 : Nat) := N3.canonical hInt2 (2272768817859902484126447688919429611723761) (-397628038485504664233649927978706585750801) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4400975094228345471439002831078296680597841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4400975094228345471439002831078296680597841 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4400975094228345471439002831078296680597841 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25155165114707730163477834798061346025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25155165114707730163477834798061346025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25155165114707730163477834798061346025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3144395639338466270434729349757668253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4400975094228345471439002831078296680597841 : Int) * 8 * (3144395639338466270434729349757668253125000 : Int) = (4400975094228345471439002831078296680597841 : Int) * 25155165114707730163477834798061346025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G032082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4400975094228345471439002831078296680597841) (3144395639338466270434729349757668253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3144395639338466270434729349757668253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3144395639338466270434729349757668253124999 rfl
  have hInt42 : (4 : Int) * 3144395639338466270434729349757668253125000 < (4400975094228345471439002831078296680597841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625342725331171332578091094204217029293522 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G032082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G032082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4400975094228345471439002831078296680597841 : Int) - (Nat.log2 25155165114707730163477834798061346025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G032082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G032082E2LogDown_exact : rdn (q11EdgeS001G032082E2LogArgument / pow2z q11EdgeS001G032082E2LogK) = q11EdgeS001G032082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G032082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G032082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G032082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G032082E2LogArgument = N3.frac (4400975094228345471439002831078296680597841) (25155165114707730163477834798061346025000000) := rfl
  have hInt11 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4400975094228345471439002831078296680597841 : Int) * 4 * (6288791278676932540869458699515336506250000 : Int) = (4400975094228345471439002831078296680597841 : Int) * 25155165114707730163477834798061346025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082E2LogArgument / pow2z q11EdgeS001G032082E2LogK) = N3.frac (4400975094228345471439002831078296680597841) (6288791278676932540869458699515336506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6288791278676932540869458699515336506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (769452041772 : Int) * 6288791278676932540869458699515336506250000 ≤ (4400975094228345471439002831078296680597841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 730721611263287434666843027878175666231616 rfl
  have hInt19 : (4400975094228345471439002831078296680597841 : Int) * 1099511627776 < ((769452041772 : Int)+1) * 6288791278676932540869458699515336506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5558069667413645106202615671637160840018383 rfl
  have hBridge20 : (rdn (q11EdgeS001G032082E2LogArgument / pow2z q11EdgeS001G032082E2LogK)) = N3.frac (769452041772) 1099511627776 := root129_rdn_cert (769452041772 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G032082E2LogDown = N3.frac (192363010443) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (769452041772 : Int) * 274877906944 = (192363010443 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G032082E2LogArgument / pow2z q11EdgeS001G032082E2LogK)) = q11EdgeS001G032082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G032082E2LogUp_exact : rup (q11EdgeS001G032082E2LogArgument / pow2z q11EdgeS001G032082E2LogK) = q11EdgeS001G032082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G032082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G032082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G032082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G032082E2LogArgument = N3.frac (4400975094228345471439002831078296680597841) (25155165114707730163477834798061346025000000) := rfl
  have hInt18 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4400975094228345471439002831078296680597841 : Int) * 4 * (6288791278676932540869458699515336506250000 : Int) = (4400975094228345471439002831078296680597841 : Int) * 25155165114707730163477834798061346025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G032082E2LogArgument / pow2z q11EdgeS001G032082E2LogK) = N3.frac (4400975094228345471439002831078296680597841) (6288791278676932540869458699515336506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6288791278676932540869458699515336506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((769452041773 : Int)-1) * 6288791278676932540869458699515336506250000 < (4400975094228345471439002831078296680597841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730721611263287434666843027878175666231615 rfl
  have hInt26 : (4400975094228345471439002831078296680597841 : Int) * 1099511627776 ≤ (769452041773 : Int) * 6288791278676932540869458699515336506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5558069667413645106202615671637160840018384 rfl
  have hBridge27 : (rup (q11EdgeS001G032082E2LogArgument / pow2z q11EdgeS001G032082E2LogK)) = N3.frac (769452041773) 1099511627776 := root129_rup_cert (769452041773 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G032082E2LogUp = N3.frac (769452041773) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (769452041773 : Int) * 1099511627776 = (769452041773 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G032082E2LogArgument / pow2z q11EdgeS001G032082E2LogK)) = q11EdgeS001G032082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G032082E2LogY_exact : logCoordinate q11EdgeS001G032082E2LogDown = q11EdgeS001G032082E2LogY := by
  have hBridge1 : q11EdgeS001G032082E2LogDown = N3.frac (192363010443) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((192363010443 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-82514896501 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082E2LogDown - (1 : Rat)) = N3.frac (-82514896501) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((192363010443 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (467240917387 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082E2LogDown + (1 : Rat)) = N3.frac (467240917387) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-82514896501 : Int) * 274877906944 * (467240917387 : Int) = (-82514896501 : Int) * 274877906944 * (467240917387 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082E2LogDown - (1 : Rat)) / (q11EdgeS001G032082E2LogDown + (1 : Rat))) = N3.frac (-82514896501) (467240917387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082E2LogDown = ((q11EdgeS001G032082E2LogDown - (1 : Rat)) / (q11EdgeS001G032082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082E2LogDown = N3.frac (-82514896501) (467240917387) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082E2LogY = N3.frac (-82514896501) (467240917387) := rfl
  have hInt23 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-82514896501 : Int) * 467240917387 = (-82514896501 : Int) * 467240917387 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082E2LogDown = q11EdgeS001G032082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082E2LogH0 : Rat := ((1736556854299749506887492206771728041174904935830286468968417417687187972436480967768488993431812258276058792148263872652 : Rat) / 1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785)
def q11EdgeS001G032082E2LogH1 : Rat := ((2673884872436110855300076725630709441920397414389790092961797405234301775108465120664610753764867 : Rat) / 7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265)
def q11EdgeS001G032082E2LogH2 : Rat := ((7375345246739911052827101691753001779491584348053668053847739240737558112 : Rat) / 36053584276964266976457007203034481284785978625166612350391617209955315185)
def q11EdgeS001G032082E2LogH3 : Rat := ((4835818714841880650046662512126685513974496654015 : Rat) / 33029097456657476013999895507190456820077450251173)
def q11EdgeS001G032082E2LogH4 : Rat := ((2462733196988235626372468 : Rat) / 21613093413183890531869131)
def q11EdgeS001G032082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082E2LogP1 : Rat := ((6808708144570742043001 : Rat) / 218314074880645358907769)
def q11EdgeS001G032082E2LogP2 : Rat := ((46358506597943956728933960279936955333086001 : Rat) / 47661035290992028880230729447605276796648557361)
def q11EdgeS001G032082E2LogP3 : Rat := ((315641541443557500602062127765752577241927891419377330660773129001 : Rat) / 10405074827406714856120348399144150442939676370899455223778244505037609)
def q11EdgeS001G032082E2LogP4 : Rat := ((2149111133991613368901026131135686323270658206063201133263606420146106857080194062172001 : Rat) / 2271574285009187631039736080388726441741605091143751287775408837547063757793397217362507284321)
def q11EdgeS001G032082E2LogP5 : Rat := ((14632670481596361251786262219187035370532015792344737327568443391784332614611530364737350618213741062200215001 : Rat) / 495916638554444230670268431349119912548890421156729435555242494608911557792218706704724602963557275540420706898789849)
def q11EdgeS001G032082E2LogP6 : Rat := ((99629582684865027221029891911790405846121702166784117623357687397472086505794748045937190399556675683521175370991022669772187258001 : Rat) / 108265582163932876951534944994998091935935024051206926928717917662702097313530624250622711606770443790460702176458578962584847020178504436881)
theorem q11EdgeS001G032082E2LogH6_exact : hsum (q11EdgeS001G032082E2LogY ^ 2) 6 0 = q11EdgeS001G032082E2LogH6 := by
  have hBridge1 : q11EdgeS001G032082E2LogY = N3.frac (-82514896501) (467240917387) := rfl
  have hInt2 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-82514896501 : Int) * (-82514896501 : Int) * (218314074880645358907769 : Int) = (6808708144570742043001 : Int) * 467240917387 * 467240917387 := rfl
  have hBridge6 : (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) = N3.frac (6808708144570742043001) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E2LogY ^ 2) = (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) := pow_two q11EdgeS001G032082E2LogY
  have hBridge8 : (q11EdgeS001G032082E2LogY ^ 2) = N3.frac (6808708144570742043001) (218314074880645358907769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082E2LogH5_exact : hsum (q11EdgeS001G032082E2LogY ^ 2) 5 1 = q11EdgeS001G032082E2LogH5 := by
  have hBridge1 : q11EdgeS001G032082E2LogY = N3.frac (-82514896501) (467240917387) := rfl
  have hInt2 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-82514896501 : Int) * (-82514896501 : Int) * (218314074880645358907769 : Int) = (6808708144570742043001 : Int) * 467240917387 * 467240917387 := rfl
  have hBridge6 : (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) = N3.frac (6808708144570742043001) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E2LogY ^ 2) = (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) := pow_two q11EdgeS001G032082E2LogY
  have hBridge8 : (q11EdgeS001G032082E2LogY ^ 2) = N3.frac (6808708144570742043001) (218314074880645358907769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6808708144570742043001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 218314074880645358907769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH6)) = q11EdgeS001G032082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082E2LogY ^ 2) 5 0 q11EdgeS001G032082E2LogH6 q11EdgeS001G032082E2LogH5 q11EdgeS001G032082E2LogH6_exact hBridge32
theorem q11EdgeS001G032082E2LogH4_exact : hsum (q11EdgeS001G032082E2LogY ^ 2) 4 2 = q11EdgeS001G032082E2LogH4 := by
  have hBridge1 : q11EdgeS001G032082E2LogY = N3.frac (-82514896501) (467240917387) := rfl
  have hInt2 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-82514896501 : Int) * (-82514896501 : Int) * (218314074880645358907769 : Int) = (6808708144570742043001 : Int) * 467240917387 * 467240917387 := rfl
  have hBridge6 : (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) = N3.frac (6808708144570742043001) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E2LogY ^ 2) = (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) := pow_two q11EdgeS001G032082E2LogY
  have hBridge8 : (q11EdgeS001G032082E2LogY ^ 2) = N3.frac (6808708144570742043001) (218314074880645358907769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E2LogH4 = N3.frac (2462733196988235626372468) (21613093413183890531869131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2401454823687098947985459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6808708144570742043001 : Int) * (1 : Int) * (2401454823687098947985459 : Int) = (6808708144570742043001 : Int) * 218314074880645358907769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH5) = N3.frac (6808708144570742043001) (2401454823687098947985459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2401454823687098947985459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21613093413183890531869131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2401454823687098947985459 + (6808708144570742043001 : Int) * 9) * (21613093413183890531869131 : Int) = (2462733196988235626372468 : Int) * 9 * 2401454823687098947985459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH5)) = N3.frac (2462733196988235626372468) (21613093413183890531869131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21613093413183890531869131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21613093413183890531869131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2462733196988235626372468 : Int) * 21613093413183890531869131 = (2462733196988235626372468 : Int) * 21613093413183890531869131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH5)) = q11EdgeS001G032082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082E2LogY ^ 2) 4 1 q11EdgeS001G032082E2LogH5 q11EdgeS001G032082E2LogH4 q11EdgeS001G032082E2LogH5_exact hBridge32
theorem q11EdgeS001G032082E2LogH3_exact : hsum (q11EdgeS001G032082E2LogY ^ 2) 3 3 = q11EdgeS001G032082E2LogH3 := by
  have hBridge1 : q11EdgeS001G032082E2LogY = N3.frac (-82514896501) (467240917387) := rfl
  have hInt2 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-82514896501 : Int) * (-82514896501 : Int) * (218314074880645358907769 : Int) = (6808708144570742043001 : Int) * 467240917387 * 467240917387 := rfl
  have hBridge6 : (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) = N3.frac (6808708144570742043001) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E2LogY ^ 2) = (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) := pow_two q11EdgeS001G032082E2LogY
  have hBridge8 : (q11EdgeS001G032082E2LogY ^ 2) = N3.frac (6808708144570742043001) (218314074880645358907769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E2LogH3 = N3.frac (4835818714841880650046662512126685513974496654015) (33029097456657476013999895507190456820077450251173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082E2LogH4 = N3.frac (2462733196988235626372468) (21613093413183890531869131) := rfl
  have hInt19 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21613093413183890531869131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4718442493808210859142842215312922402868207178739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6808708144570742043001 : Int) * (2462733196988235626372468 : Int) * (4718442493808210859142842215312922402868207178739 : Int) = (16768031576238541557688613830537587300898496468 : Int) * 218314074880645358907769 * 21613093413183890531869131 := rfl
  have hBridge23 : ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH4) = N3.frac (16768031576238541557688613830537587300898496468) (4718442493808210859142842215312922402868207178739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4718442493808210859142842215312922402868207178739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33029097456657476013999895507190456820077450251173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4718442493808210859142842215312922402868207178739 + (16768031576238541557688613830537587300898496468 : Int) * 7) * (33029097456657476013999895507190456820077450251173 : Int) = (4835818714841880650046662512126685513974496654015 : Int) * 7 * 4718442493808210859142842215312922402868207178739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH4)) = N3.frac (4835818714841880650046662512126685513974496654015) (33029097456657476013999895507190456820077450251173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33029097456657476013999895507190456820077450251173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33029097456657476013999895507190456820077450251173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4835818714841880650046662512126685513974496654015 : Int) * 33029097456657476013999895507190456820077450251173 = (4835818714841880650046662512126685513974496654015 : Int) * 33029097456657476013999895507190456820077450251173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH4)) = q11EdgeS001G032082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082E2LogY ^ 2) 3 2 q11EdgeS001G032082E2LogH4 q11EdgeS001G032082E2LogH3 q11EdgeS001G032082E2LogH4_exact hBridge32
theorem q11EdgeS001G032082E2LogH2_exact : hsum (q11EdgeS001G032082E2LogY ^ 2) 2 4 = q11EdgeS001G032082E2LogH2 := by
  have hBridge1 : q11EdgeS001G032082E2LogY = N3.frac (-82514896501) (467240917387) := rfl
  have hInt2 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-82514896501 : Int) * (-82514896501 : Int) * (218314074880645358907769 : Int) = (6808708144570742043001 : Int) * 467240917387 * 467240917387 := rfl
  have hBridge6 : (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) = N3.frac (6808708144570742043001) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E2LogY ^ 2) = (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) := pow_two q11EdgeS001G032082E2LogY
  have hBridge8 : (q11EdgeS001G032082E2LogY ^ 2) = N3.frac (6808708144570742043001) (218314074880645358907769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E2LogH2 = N3.frac (7375345246739911052827101691753001779491584348053668053847739240737558112) (36053584276964266976457007203034481284785978625166612350391617209955315185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082E2LogH3 = N3.frac (4835818714841880650046662512126685513974496654015) (33029097456657476013999895507190456820077450251173) := rfl
  have hInt19 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33029097456657476013999895507190456820077450251173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7210716855392853395291401440606896256957195725033322470078323441991063037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6808708144570742043001 : Int) * (4835818714841880650046662512126685513974496654015 : Int) * (7210716855392853395291401440606896256957195725033322470078323441991063037 : Int) = (32925678269411531507140050229221104506877724604069116753883159749299015 : Int) * 218314074880645358907769 * 33029097456657476013999895507190456820077450251173 := rfl
  have hBridge23 : ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH3) = N3.frac (32925678269411531507140050229221104506877724604069116753883159749299015) (7210716855392853395291401440606896256957195725033322470078323441991063037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7210716855392853395291401440606896256957195725033322470078323441991063037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36053584276964266976457007203034481284785978625166612350391617209955315185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7210716855392853395291401440606896256957195725033322470078323441991063037 + (32925678269411531507140050229221104506877724604069116753883159749299015 : Int) * 5) * (36053584276964266976457007203034481284785978625166612350391617209955315185 : Int) = (7375345246739911052827101691753001779491584348053668053847739240737558112 : Int) * 5 * 7210716855392853395291401440606896256957195725033322470078323441991063037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH3)) = N3.frac (7375345246739911052827101691753001779491584348053668053847739240737558112) (36053584276964266976457007203034481284785978625166612350391617209955315185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36053584276964266976457007203034481284785978625166612350391617209955315185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36053584276964266976457007203034481284785978625166612350391617209955315185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7375345246739911052827101691753001779491584348053668053847739240737558112 : Int) * 36053584276964266976457007203034481284785978625166612350391617209955315185 = (7375345246739911052827101691753001779491584348053668053847739240737558112 : Int) * 36053584276964266976457007203034481284785978625166612350391617209955315185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH3)) = q11EdgeS001G032082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082E2LogY ^ 2) 2 3 q11EdgeS001G032082E2LogH3 q11EdgeS001G032082E2LogH2 q11EdgeS001G032082E2LogH3_exact hBridge32
theorem q11EdgeS001G032082E2LogH1_exact : hsum (q11EdgeS001G032082E2LogY ^ 2) 1 5 = q11EdgeS001G032082E2LogH1 := by
  have hBridge1 : q11EdgeS001G032082E2LogY = N3.frac (-82514896501) (467240917387) := rfl
  have hInt2 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-82514896501 : Int) * (-82514896501 : Int) * (218314074880645358907769 : Int) = (6808708144570742043001 : Int) * 467240917387 * 467240917387 := rfl
  have hBridge6 : (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) = N3.frac (6808708144570742043001) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E2LogY ^ 2) = (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) := pow_two q11EdgeS001G032082E2LogY
  have hBridge8 : (q11EdgeS001G032082E2LogY ^ 2) = N3.frac (6808708144570742043001) (218314074880645358907769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E2LogH1 = N3.frac (2673884872436110855300076725630709441920397414389790092961797405234301775108465120664610753764867) (7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082E2LogH2 = N3.frac (7375345246739911052827101691753001779491584348053668053847739240737558112) (36053584276964266976457007203034481284785978625166612350391617209955315185) := rfl
  have hInt19 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36053584276964266976457007203034481284785978625166612350391617209955315185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6808708144570742043001 : Int) * (7375345246739911052827101691753001779491584348053668053847739240737558112 : Int) * (7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265 : Int) = (50216573250499141449181552781730401708843534118757355581200197867443134857091334610914840374112 : Int) * 218314074880645358907769 * 36053584276964266976457007203034481284785978625166612350391617209955315185 := rfl
  have hBridge23 : ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH2) = N3.frac (50216573250499141449181552781730401708843534118757355581200197867443134857091334610914840374112) (7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265 + (50216573250499141449181552781730401708843534118757355581200197867443134857091334610914840374112 : Int) * 3) * (7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265 : Int) = (2673884872436110855300076725630709441920397414389790092961797405234301775108465120664610753764867 : Int) * 3 * 7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH2)) = N3.frac (2673884872436110855300076725630709441920397414389790092961797405234301775108465120664610753764867) (7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2673884872436110855300076725630709441920397414389790092961797405234301775108465120664610753764867 : Int) * 7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265 = (2673884872436110855300076725630709441920397414389790092961797405234301775108465120664610753764867 : Int) * 7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH2)) = q11EdgeS001G032082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082E2LogY ^ 2) 1 4 q11EdgeS001G032082E2LogH2 q11EdgeS001G032082E2LogH1 q11EdgeS001G032082E2LogH2_exact hBridge32
theorem q11EdgeS001G032082E2LogH0_exact : hsum (q11EdgeS001G032082E2LogY ^ 2) 0 6 = q11EdgeS001G032082E2LogH0 := by
  have hBridge1 : q11EdgeS001G032082E2LogY = N3.frac (-82514896501) (467240917387) := rfl
  have hInt2 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-82514896501 : Int) * (-82514896501 : Int) * (218314074880645358907769 : Int) = (6808708144570742043001 : Int) * 467240917387 * 467240917387 := rfl
  have hBridge6 : (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) = N3.frac (6808708144570742043001) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E2LogY ^ 2) = (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) := pow_two q11EdgeS001G032082E2LogY
  have hBridge8 : (q11EdgeS001G032082E2LogY ^ 2) = N3.frac (6808708144570742043001) (218314074880645358907769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E2LogH0 = N3.frac (1736556854299749506887492206771728041174904935830286468968417417687187972436480967768488993431812258276058792148263872652) (1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082E2LogH1 = N3.frac (2673884872436110855300076725630709441920397414389790092961797405234301775108465120664610753764867) (7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265) := rfl
  have hInt19 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6808708144570742043001 : Int) * (2673884872436110855300076725630709441920397414389790092961797405234301775108465120664610753764867 : Int) * (1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785 : Int) = (18205701708600247615012092147027544192999626522218974769502173867309424686443149036618244163086298528501042743957045867 : Int) * 218314074880645358907769 * 7871004897556835141552685518546937120634661640813098212141791622100575920754121358161087740172265 := rfl
  have hBridge23 : ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH1) = N3.frac (18205701708600247615012092147027544192999626522218974769502173867309424686443149036618244163086298528501042743957045867) (1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785 + (18205701708600247615012092147027544192999626522218974769502173867309424686443149036618244163086298528501042743957045867 : Int) * 1) * (1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785 : Int) = (1736556854299749506887492206771728041174904935830286468968417417687187972436480967768488993431812258276058792148263872652 : Int) * 1 * 1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH1)) = N3.frac (1736556854299749506887492206771728041174904935830286468968417417687187972436480967768488993431812258276058792148263872652) (1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1736556854299749506887492206771728041174904935830286468968417417687187972436480967768488993431812258276058792148263872652 : Int) * 1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785 = (1736556854299749506887492206771728041174904935830286468968417417687187972436480967768488993431812258276058792148263872652 : Int) * 1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082E2LogY ^ 2) * q11EdgeS001G032082E2LogH1)) = q11EdgeS001G032082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082E2LogY ^ 2) 0 5 q11EdgeS001G032082E2LogH1 q11EdgeS001G032082E2LogH0 q11EdgeS001G032082E2LogH1_exact hBridge32
theorem q11EdgeS001G032082E2LogP0_exact : (q11EdgeS001G032082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082E2LogP0 := by
  have hBridge1 : q11EdgeS001G032082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082E2LogP1_exact : (q11EdgeS001G032082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082E2LogP1 := by
  have hBridge1 : q11EdgeS001G032082E2LogP1 = N3.frac (6808708144570742043001) (218314074880645358907769) := rfl
  have hBridge2 : q11EdgeS001G032082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082E2LogY = N3.frac (-82514896501) (467240917387) := rfl
  have hInt4 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-82514896501 : Int) * (-82514896501 : Int) * (218314074880645358907769 : Int) = (6808708144570742043001 : Int) * 467240917387 * 467240917387 := rfl
  have hBridge8 : (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) = N3.frac (6808708144570742043001) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E2LogY ^ 2) = (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) := pow_two q11EdgeS001G032082E2LogY
  have hBridge10 : (q11EdgeS001G032082E2LogY ^ 2) = N3.frac (6808708144570742043001) (218314074880645358907769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6808708144570742043001 : Int) * (218314074880645358907769 : Int) = (6808708144570742043001 : Int) * 1 * 218314074880645358907769 := rfl
  have hBridge15 : (q11EdgeS001G032082E2LogP0 * (q11EdgeS001G032082E2LogY ^ 2)) = N3.frac (6808708144570742043001) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6808708144570742043001 : Int) * 218314074880645358907769 = (6808708144570742043001 : Int) * 218314074880645358907769 := rfl
  have hBridge19 : (q11EdgeS001G032082E2LogP0 * (q11EdgeS001G032082E2LogY ^ 2)) = q11EdgeS001G032082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E2LogY ^ 2) 0 q11EdgeS001G032082E2LogP0 q11EdgeS001G032082E2LogP1 q11EdgeS001G032082E2LogP0_exact hBridge19
theorem q11EdgeS001G032082E2LogP2_exact : (q11EdgeS001G032082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082E2LogP2 := by
  have hBridge1 : q11EdgeS001G032082E2LogP2 = N3.frac (46358506597943956728933960279936955333086001) (47661035290992028880230729447605276796648557361) := rfl
  have hBridge2 : q11EdgeS001G032082E2LogP1 = N3.frac (6808708144570742043001) (218314074880645358907769) := rfl
  have hBridge3 : q11EdgeS001G032082E2LogY = N3.frac (-82514896501) (467240917387) := rfl
  have hInt4 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-82514896501 : Int) * (-82514896501 : Int) * (218314074880645358907769 : Int) = (6808708144570742043001 : Int) * 467240917387 * 467240917387 := rfl
  have hBridge8 : (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) = N3.frac (6808708144570742043001) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E2LogY ^ 2) = (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) := pow_two q11EdgeS001G032082E2LogY
  have hBridge10 : (q11EdgeS001G032082E2LogY ^ 2) = N3.frac (6808708144570742043001) (218314074880645358907769) := hBridge9.trans hBridge8
  have hInt11 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47661035290992028880230729447605276796648557361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6808708144570742043001 : Int) * (6808708144570742043001 : Int) * (47661035290992028880230729447605276796648557361 : Int) = (46358506597943956728933960279936955333086001 : Int) * 218314074880645358907769 * 218314074880645358907769 := rfl
  have hBridge15 : (q11EdgeS001G032082E2LogP1 * (q11EdgeS001G032082E2LogY ^ 2)) = N3.frac (46358506597943956728933960279936955333086001) (47661035290992028880230729447605276796648557361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47661035290992028880230729447605276796648557361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47661035290992028880230729447605276796648557361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46358506597943956728933960279936955333086001 : Int) * 47661035290992028880230729447605276796648557361 = (46358506597943956728933960279936955333086001 : Int) * 47661035290992028880230729447605276796648557361 := rfl
  have hBridge19 : (q11EdgeS001G032082E2LogP1 * (q11EdgeS001G032082E2LogY ^ 2)) = q11EdgeS001G032082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E2LogY ^ 2) 1 q11EdgeS001G032082E2LogP1 q11EdgeS001G032082E2LogP2 q11EdgeS001G032082E2LogP1_exact hBridge19
theorem q11EdgeS001G032082E2LogP3_exact : (q11EdgeS001G032082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082E2LogP3 := by
  have hBridge1 : q11EdgeS001G032082E2LogP3 = N3.frac (315641541443557500602062127765752577241927891419377330660773129001) (10405074827406714856120348399144150442939676370899455223778244505037609) := rfl
  have hBridge2 : q11EdgeS001G032082E2LogP2 = N3.frac (46358506597943956728933960279936955333086001) (47661035290992028880230729447605276796648557361) := rfl
  have hBridge3 : q11EdgeS001G032082E2LogY = N3.frac (-82514896501) (467240917387) := rfl
  have hInt4 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-82514896501 : Int) * (-82514896501 : Int) * (218314074880645358907769 : Int) = (6808708144570742043001 : Int) * 467240917387 * 467240917387 := rfl
  have hBridge8 : (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) = N3.frac (6808708144570742043001) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E2LogY ^ 2) = (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) := pow_two q11EdgeS001G032082E2LogY
  have hBridge10 : (q11EdgeS001G032082E2LogY ^ 2) = N3.frac (6808708144570742043001) (218314074880645358907769) := hBridge9.trans hBridge8
  have hInt11 : (47661035290992028880230729447605276796648557361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10405074827406714856120348399144150442939676370899455223778244505037609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46358506597943956728933960279936955333086001 : Int) * (6808708144570742043001 : Int) * (10405074827406714856120348399144150442939676370899455223778244505037609 : Int) = (315641541443557500602062127765752577241927891419377330660773129001 : Int) * 47661035290992028880230729447605276796648557361 * 218314074880645358907769 := rfl
  have hBridge15 : (q11EdgeS001G032082E2LogP2 * (q11EdgeS001G032082E2LogY ^ 2)) = N3.frac (315641541443557500602062127765752577241927891419377330660773129001) (10405074827406714856120348399144150442939676370899455223778244505037609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10405074827406714856120348399144150442939676370899455223778244505037609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10405074827406714856120348399144150442939676370899455223778244505037609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315641541443557500602062127765752577241927891419377330660773129001 : Int) * 10405074827406714856120348399144150442939676370899455223778244505037609 = (315641541443557500602062127765752577241927891419377330660773129001 : Int) * 10405074827406714856120348399144150442939676370899455223778244505037609 := rfl
  have hBridge19 : (q11EdgeS001G032082E2LogP2 * (q11EdgeS001G032082E2LogY ^ 2)) = q11EdgeS001G032082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E2LogY ^ 2) 2 q11EdgeS001G032082E2LogP2 q11EdgeS001G032082E2LogP3 q11EdgeS001G032082E2LogP2_exact hBridge19
theorem q11EdgeS001G032082E2LogP4_exact : (q11EdgeS001G032082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082E2LogP4 := by
  have hBridge1 : q11EdgeS001G032082E2LogP4 = N3.frac (2149111133991613368901026131135686323270658206063201133263606420146106857080194062172001) (2271574285009187631039736080388726441741605091143751287775408837547063757793397217362507284321) := rfl
  have hBridge2 : q11EdgeS001G032082E2LogP3 = N3.frac (315641541443557500602062127765752577241927891419377330660773129001) (10405074827406714856120348399144150442939676370899455223778244505037609) := rfl
  have hBridge3 : q11EdgeS001G032082E2LogY = N3.frac (-82514896501) (467240917387) := rfl
  have hInt4 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-82514896501 : Int) * (-82514896501 : Int) * (218314074880645358907769 : Int) = (6808708144570742043001 : Int) * 467240917387 * 467240917387 := rfl
  have hBridge8 : (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) = N3.frac (6808708144570742043001) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E2LogY ^ 2) = (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) := pow_two q11EdgeS001G032082E2LogY
  have hBridge10 : (q11EdgeS001G032082E2LogY ^ 2) = N3.frac (6808708144570742043001) (218314074880645358907769) := hBridge9.trans hBridge8
  have hInt11 : (10405074827406714856120348399144150442939676370899455223778244505037609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2271574285009187631039736080388726441741605091143751287775408837547063757793397217362507284321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (315641541443557500602062127765752577241927891419377330660773129001 : Int) * (6808708144570742043001 : Int) * (2271574285009187631039736080388726441741605091143751287775408837547063757793397217362507284321 : Int) = (2149111133991613368901026131135686323270658206063201133263606420146106857080194062172001 : Int) * 10405074827406714856120348399144150442939676370899455223778244505037609 * 218314074880645358907769 := rfl
  have hBridge15 : (q11EdgeS001G032082E2LogP3 * (q11EdgeS001G032082E2LogY ^ 2)) = N3.frac (2149111133991613368901026131135686323270658206063201133263606420146106857080194062172001) (2271574285009187631039736080388726441741605091143751287775408837547063757793397217362507284321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2271574285009187631039736080388726441741605091143751287775408837547063757793397217362507284321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2271574285009187631039736080388726441741605091143751287775408837547063757793397217362507284321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2149111133991613368901026131135686323270658206063201133263606420146106857080194062172001 : Int) * 2271574285009187631039736080388726441741605091143751287775408837547063757793397217362507284321 = (2149111133991613368901026131135686323270658206063201133263606420146106857080194062172001 : Int) * 2271574285009187631039736080388726441741605091143751287775408837547063757793397217362507284321 := rfl
  have hBridge19 : (q11EdgeS001G032082E2LogP3 * (q11EdgeS001G032082E2LogY ^ 2)) = q11EdgeS001G032082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E2LogY ^ 2) 3 q11EdgeS001G032082E2LogP3 q11EdgeS001G032082E2LogP4 q11EdgeS001G032082E2LogP3_exact hBridge19
theorem q11EdgeS001G032082E2LogP5_exact : (q11EdgeS001G032082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082E2LogP5 := by
  have hBridge1 : q11EdgeS001G032082E2LogP5 = N3.frac (14632670481596361251786262219187035370532015792344737327568443391784332614611530364737350618213741062200215001) (495916638554444230670268431349119912548890421156729435555242494608911557792218706704724602963557275540420706898789849) := rfl
  have hBridge2 : q11EdgeS001G032082E2LogP4 = N3.frac (2149111133991613368901026131135686323270658206063201133263606420146106857080194062172001) (2271574285009187631039736080388726441741605091143751287775408837547063757793397217362507284321) := rfl
  have hBridge3 : q11EdgeS001G032082E2LogY = N3.frac (-82514896501) (467240917387) := rfl
  have hInt4 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-82514896501 : Int) * (-82514896501 : Int) * (218314074880645358907769 : Int) = (6808708144570742043001 : Int) * 467240917387 * 467240917387 := rfl
  have hBridge8 : (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) = N3.frac (6808708144570742043001) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E2LogY ^ 2) = (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) := pow_two q11EdgeS001G032082E2LogY
  have hBridge10 : (q11EdgeS001G032082E2LogY ^ 2) = N3.frac (6808708144570742043001) (218314074880645358907769) := hBridge9.trans hBridge8
  have hInt11 : (2271574285009187631039736080388726441741605091143751287775408837547063757793397217362507284321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (495916638554444230670268431349119912548890421156729435555242494608911557792218706704724602963557275540420706898789849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2149111133991613368901026131135686323270658206063201133263606420146106857080194062172001 : Int) * (6808708144570742043001 : Int) * (495916638554444230670268431349119912548890421156729435555242494608911557792218706704724602963557275540420706898789849 : Int) = (14632670481596361251786262219187035370532015792344737327568443391784332614611530364737350618213741062200215001 : Int) * 2271574285009187631039736080388726441741605091143751287775408837547063757793397217362507284321 * 218314074880645358907769 := rfl
  have hBridge15 : (q11EdgeS001G032082E2LogP4 * (q11EdgeS001G032082E2LogY ^ 2)) = N3.frac (14632670481596361251786262219187035370532015792344737327568443391784332614611530364737350618213741062200215001) (495916638554444230670268431349119912548890421156729435555242494608911557792218706704724602963557275540420706898789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (495916638554444230670268431349119912548890421156729435555242494608911557792218706704724602963557275540420706898789849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (495916638554444230670268431349119912548890421156729435555242494608911557792218706704724602963557275540420706898789849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14632670481596361251786262219187035370532015792344737327568443391784332614611530364737350618213741062200215001 : Int) * 495916638554444230670268431349119912548890421156729435555242494608911557792218706704724602963557275540420706898789849 = (14632670481596361251786262219187035370532015792344737327568443391784332614611530364737350618213741062200215001 : Int) * 495916638554444230670268431349119912548890421156729435555242494608911557792218706704724602963557275540420706898789849 := rfl
  have hBridge19 : (q11EdgeS001G032082E2LogP4 * (q11EdgeS001G032082E2LogY ^ 2)) = q11EdgeS001G032082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E2LogY ^ 2) 4 q11EdgeS001G032082E2LogP4 q11EdgeS001G032082E2LogP5 q11EdgeS001G032082E2LogP4_exact hBridge19
theorem q11EdgeS001G032082E2LogP6_exact : (q11EdgeS001G032082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082E2LogP6 := by
  have hBridge1 : q11EdgeS001G032082E2LogP6 = N3.frac (99629582684865027221029891911790405846121702166784117623357687397472086505794748045937190399556675683521175370991022669772187258001) (108265582163932876951534944994998091935935024051206926928717917662702097313530624250622711606770443790460702176458578962584847020178504436881) := rfl
  have hBridge2 : q11EdgeS001G032082E2LogP5 = N3.frac (14632670481596361251786262219187035370532015792344737327568443391784332614611530364737350618213741062200215001) (495916638554444230670268431349119912548890421156729435555242494608911557792218706704724602963557275540420706898789849) := rfl
  have hBridge3 : q11EdgeS001G032082E2LogY = N3.frac (-82514896501) (467240917387) := rfl
  have hInt4 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-82514896501 : Int) * (-82514896501 : Int) * (218314074880645358907769 : Int) = (6808708144570742043001 : Int) * 467240917387 * 467240917387 := rfl
  have hBridge8 : (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) = N3.frac (6808708144570742043001) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E2LogY ^ 2) = (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) := pow_two q11EdgeS001G032082E2LogY
  have hBridge10 : (q11EdgeS001G032082E2LogY ^ 2) = N3.frac (6808708144570742043001) (218314074880645358907769) := hBridge9.trans hBridge8
  have hInt11 : (495916638554444230670268431349119912548890421156729435555242494608911557792218706704724602963557275540420706898789849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108265582163932876951534944994998091935935024051206926928717917662702097313530624250622711606770443790460702176458578962584847020178504436881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14632670481596361251786262219187035370532015792344737327568443391784332614611530364737350618213741062200215001 : Int) * (6808708144570742043001 : Int) * (108265582163932876951534944994998091935935024051206926928717917662702097313530624250622711606770443790460702176458578962584847020178504436881 : Int) = (99629582684865027221029891911790405846121702166784117623357687397472086505794748045937190399556675683521175370991022669772187258001 : Int) * 495916638554444230670268431349119912548890421156729435555242494608911557792218706704724602963557275540420706898789849 * 218314074880645358907769 := rfl
  have hBridge15 : (q11EdgeS001G032082E2LogP5 * (q11EdgeS001G032082E2LogY ^ 2)) = N3.frac (99629582684865027221029891911790405846121702166784117623357687397472086505794748045937190399556675683521175370991022669772187258001) (108265582163932876951534944994998091935935024051206926928717917662702097313530624250622711606770443790460702176458578962584847020178504436881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108265582163932876951534944994998091935935024051206926928717917662702097313530624250622711606770443790460702176458578962584847020178504436881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108265582163932876951534944994998091935935024051206926928717917662702097313530624250622711606770443790460702176458578962584847020178504436881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99629582684865027221029891911790405846121702166784117623357687397472086505794748045937190399556675683521175370991022669772187258001 : Int) * 108265582163932876951534944994998091935935024051206926928717917662702097313530624250622711606770443790460702176458578962584847020178504436881 = (99629582684865027221029891911790405846121702166784117623357687397472086505794748045937190399556675683521175370991022669772187258001 : Int) * 108265582163932876951534944994998091935935024051206926928717917662702097313530624250622711606770443790460702176458578962584847020178504436881 := rfl
  have hBridge19 : (q11EdgeS001G032082E2LogP5 * (q11EdgeS001G032082E2LogY ^ 2)) = q11EdgeS001G032082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E2LogY ^ 2) 5 q11EdgeS001G032082E2LogP5 q11EdgeS001G032082E2LogP6 q11EdgeS001G032082E2LogP5_exact hBridge19
def q11EdgeS001G032082E2LogPositive : QI := ⟨((-958354741391 : Rat) / 549755813888), ((-1916709482041 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082E2LogPositive_exact : logPos q11EdgeS001G032082E2LogArgument q11EdgeS001G032082E2LogK = q11EdgeS001G032082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082E2LogArgument q11EdgeS001G032082E2LogK q11EdgeS001G032082E2LogDown q11EdgeS001G032082E2LogUp q11EdgeS001G032082E2LogY q11EdgeS001G032082E2LogH0 q11EdgeS001G032082E2LogP6 q11EdgeS001G032082E2LogPositive
    q11EdgeS001G032082E2LogDown_exact q11EdgeS001G032082E2LogUp_exact q11EdgeS001G032082E2LogY_exact q11EdgeS001G032082E2LogH0_exact q11EdgeS001G032082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082E2LogDown = N3.frac (192363010443) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G032082E2LogUp = N3.frac (769452041773) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082E2LogY = N3.frac (-82514896501) (467240917387) := rfl
  have hBridge7 : q11EdgeS001G032082E2LogH0 = N3.frac (1736556854299749506887492206771728041174904935830286468968417417687187972436480967768488993431812258276058792148263872652) (1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785) := rfl
  have hBridge8 : q11EdgeS001G032082E2LogP6 = N3.frac (99629582684865027221029891911790405846121702166784117623357687397472086505794748045937190399556675683521175370991022669772187258001) (108265582163932876951534944994998091935935024051206926928717917662702097313530624250622711606770443790460702176458578962584847020178504436881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (192363010443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192363010442 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (467240917387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467240917386 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-82514896501 : Int) * 1 < (0 : Int) * 467240917387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82514896500 rfl
  have hBridge16 : q11EdgeS001G032082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G032082E2LogY) = N3.frac (82514896501) (467240917387) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-82514896501) (467240917387))
  have hInt18 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (802883968929697402039119124959959975419940261460267446189615459182658834837648955188223701863030576821150917764429374515850303810795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-82514896501 : Int) * (1736556854299749506887492206771728041174904935830286468968417417687187972436480967768488993431812258276058792148263872652 : Int) * (802883968929697402039119124959959975419940261460267446189615459182658834837648955188223701863030576821150917764429374515850303810795 : Int) = (-143291809100645967391047206093213230650466747218550134488109711458224002339328267852073186222183657292512071920305064898717224390652 : Int) * 467240917387 * 1718351152591149259272480114624700496981905309308067494198915243819878547750037818731870749268725959747557749404306826785 := rfl
  have hBridge22 : (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogH0) = N3.frac (-143291809100645967391047206093213230650466747218550134488109711458224002339328267852073186222183657292512071920305064898717224390652) (802883968929697402039119124959959975419940261460267446189615459182658834837648955188223701863030576821150917764429374515850303810795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (802883968929697402039119124959959975419940261460267446189615459182658834837648955188223701863030576821150917764429374515850303810795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (802883968929697402039119124959959975419940261460267446189615459182658834837648955188223701863030576821150917764429374515850303810795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-143291809100645967391047206093213230650466747218550134488109711458224002339328267852073186222183657292512071920305064898717224390652 : Int) * (802883968929697402039119124959959975419940261460267446189615459182658834837648955188223701863030576821150917764429374515850303810795 : Int) = (-286583618201291934782094412186426461300933494437100268976219422916448004678656535704146372444367314585024143840610129797434448781304 : Int) * 1 * 802883968929697402039119124959959975419940261460267446189615459182658834837648955188223701863030576821150917764429374515850303810795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogH0)) = N3.frac (-286583618201291934782094412186426461300933494437100268976219422916448004678656535704146372444367314585024143840610129797434448781304) (802883968929697402039119124959959975419940261460267446189615459182658834837648955188223701863030576821150917764429374515850303810795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (108265582163932876951534944994998091935935024051206926928717917662702097313530624250622711606770443790460702176458578962584847020178504436881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50586109931713622050725375637251492602460847469309833802743234204465258782062997042779745177164954956971976084300693989284522670533257713585928276949947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82514896501 : Int) * (99629582684865027221029891911790405846121702166784117623357687397472086505794748045937190399556675683521175370991022669772187258001 : Int) * (50586109931713622050725375637251492602460847469309833802743234204465258782062997042779745177164954956971976084300693989284522670533257713585928276949947 : Int) = (8220924703679459420297829181728602359997517586542138905701969675705121267062172371759879259366149930309373216979194513396396732842343499154501 : Int) * 467240917387 * 108265582163932876951534944994998091935935024051206926928717917662702097313530624250622711606770443790460702176458578962584847020178504436881 := rfl
  have hBridge32 : ((-q11EdgeS001G032082E2LogY) * q11EdgeS001G032082E2LogP6) = N3.frac (8220924703679459420297829181728602359997517586542138905701969675705121267062172371759879259366149930309373216979194513396396732842343499154501) (50586109931713622050725375637251492602460847469309833802743234204465258782062997042779745177164954956971976084300693989284522670533257713585928276949947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (467240917387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-82514896501 : Int) * (-82514896501 : Int) * (218314074880645358907769 : Int) = (6808708144570742043001 : Int) * 467240917387 * 467240917387 := rfl
  have hBridge37 : (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) = N3.frac (6808708144570742043001) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G032082E2LogY ^ 2) = (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogY) := pow_two q11EdgeS001G032082E2LogY
  have hBridge39 : (q11EdgeS001G032082E2LogY ^ 2) = N3.frac (6808708144570742043001) (218314074880645358907769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 218314074880645358907769 - (6808708144570742043001 : Int) * 1) * (218314074880645358907769 : Int) = (211505366736074616864768 : Int) * 1 * 218314074880645358907769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G032082E2LogY ^ 2)) = N3.frac (211505366736074616864768) (218314074880645358907769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (50586109931713622050725375637251492602460847469309833802743234204465258782062997042779745177164954956971976084300693989284522670533257713585928276949947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (218314074880645358907769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (49008446838381179539487546057083653620856851496180720168968768492779434033913751793709161694162235143113186737540526685742845156680563018270447851536384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (211505366736074616864768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8220924703679459420297829181728602359997517586542138905701969675705121267062172371759879259366149930309373216979194513396396732842343499154501 : Int) * 218314074880645358907769 * (49008446838381179539487546057083653620856851496180720168968768492779434033913751793709161694162235143113186737540526685742845156680563018270447851536384 : Int) = (8220924703679459420297829181728602359997517586542138905701969675705121267062172371759879259366149930309373216979194513396396732842343499154501 : Int) * 50586109931713622050725375637251492602460847469309833802743234204465258782062997042779745177164954956971976084300693989284522670533257713585928276949947 * (211505366736074616864768 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G032082E2LogY) * q11EdgeS001G032082E2LogP6) / ((1 : Rat) - (q11EdgeS001G032082E2LogY ^ 2))) = N3.frac (8220924703679459420297829181728602359997517586542138905701969675705121267062172371759879259366149930309373216979194513396396732842343499154501) (49008446838381179539487546057083653620856851496180720168968768492779434033913751793709161694162235143113186737540526685742845156680563018270447851536384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (49008446838381179539487546057083653620856851496180720168968768492779434033913751793709161694162235143113186737540526685742845156680563018270447851536384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (24504223419190589769743773028541826810428425748090360084484384246389717016956875896854580847081117571556593368770263342871422578340281509135223925768192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8220924703679459420297829181728602359997517586542138905701969675705121267062172371759879259366149930309373216979194513396396732842343499154501 : Int) * (24504223419190589769743773028541826810428425748090360084484384246389717016956875896854580847081117571556593368770263342871422578340281509135223925768192 : Int) = (8220924703679459420297829181728602359997517586542138905701969675705121267062172371759879259366149930309373216979194513396396732842343499154501 : Int) * 1 * 49008446838381179539487546057083653620856851496180720168968768492779434033913751793709161694162235143113186737540526685742845156680563018270447851536384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G032082E2LogY) * q11EdgeS001G032082E2LogP6) / ((1 : Rat) - (q11EdgeS001G032082E2LogY ^ 2)))) = N3.frac (8220924703679459420297829181728602359997517586542138905701969675705121267062172371759879259366149930309373216979194513396396732842343499154501) (24504223419190589769743773028541826810428425748090360084484384246389717016956875896854580847081117571556593368770263342871422578340281509135223925768192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G032082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G032082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G032082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G032082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((769452041773 : Int) * 274877906944 - (192363010443 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G032082E2LogUp - q11EdgeS001G032082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (769452041772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (192363010443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (769452041772 : Int) = (1 : Int) * 1099511627776 * (192363010443 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G032082E2LogUp - q11EdgeS001G032082E2LogDown) / q11EdgeS001G032082E2LogDown) = N3.frac (1) (769452041772) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (802883968929697402039119124959959975419940261460267446189615459182658834837648955188223701863030576821150917764429374515850303810795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (24504223419190589769743773028541826810428425748090360084484384246389717016956875896854580847081117571556593368770263342871422578340281509135223925768192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9434126016388377061351352615988603322014943913014788632526487934860041051528397220289013626126230265049288446976551387005497692661008381017061211420753920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-286583618201291934782094412186426461300933494437100268976219422916448004678656535704146372444367314585024143840610129797434448781304 : Int) * 24504223419190589769743773028541826810428425748090360084484384246389717016956875896854580847081117571556593368770263342871422578340281509135223925768192 - (8220924703679459420297829181728602359997517586542138905701969675705121267062172371759879259366149930309373216979194513396396732842343499154501 : Int) * 802883968929697402039119124959959975419940261460267446189615459182658834837648955188223701863030576821150917764429374515850303810795) * (9434126016388377061351352615988603322014943913014788632526487934860041051528397220289013626126230265049288446976551387005497692661008381017061211420753920 : Int) = (-3367442962510358194592698701223942063468321543850876316047951650795362375508824244308756765665915141651888407276795971502651235858247012911069090673077189 : Int) * 802883968929697402039119124959959975419940261460267446189615459182658834837648955188223701863030576821150917764429374515850303810795 * 24504223419190589769743773028541826810428425748090360084484384246389717016956875896854580847081117571556593368770263342871422578340281509135223925768192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082E2LogY) * q11EdgeS001G032082E2LogP6) / ((1 : Rat) - (q11EdgeS001G032082E2LogY ^ 2))))) = N3.frac (-3367442962510358194592698701223942063468321543850876316047951650795362375508824244308756765665915141651888407276795971502651235858247012911069090673077189) (9434126016388377061351352615988603322014943913014788632526487934860041051528397220289013626126230265049288446976551387005497692661008381017061211420753920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G032082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9434126016388377061351352615988603322014943913014788632526487934860041051528397220289013626126230265049288446976551387005497692661008381017061211420753920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (899708367956960397849211942290172893716329947759131301167153161512378792908515665081883776295302416329315991113333834362554330125904882528024788992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3367442962510358194592698701223942063468321543850876316047951650795362375508824244308756765665915141651888407276795971502651235858247012911069090673077189 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 9434126016388377061351352615988603322014943913014788632526487934860041051528397220289013626126230265049288446976551387005497692661008381017061211420753920) * (899708367956960397849211942290172893716329947759131301167153161512378792908515665081883776295302416329315991113333834362554330125904882528024788992000000000000000000000 : Int) = (-1568405023682024203011268603906122407207491547431397372731923811111422676672287914360007748812155007427746052962439360855539844719119764651876346895734318769070733856437 : Int) * 9434126016388377061351352615988603322014943913014788632526487934860041051528397220289013626126230265049288446976551387005497692661008381017061211420753920 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082E2LogY) * q11EdgeS001G032082E2LogP6) / ((1 : Rat) - (q11EdgeS001G032082E2LogY ^ 2))))) + ((q11EdgeS001G032082E2LogK : Rat) * L2.hi)) = N3.frac (-1568405023682024203011268603906122407207491547431397372731923811111422676672287914360007748812155007427746052962439360855539844719119764651876346895734318769070733856437) (899708367956960397849211942290172893716329947759131301167153161512378792908515665081883776295302416329315991113333834362554330125904882528024788992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (802883968929697402039119124959959975419940261460267446189615459182658834837648955188223701863030576821150917764429374515850303810795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (24504223419190589769743773028541826810428425748090360084484384246389717016956875896854580847081117571556593368770263342871422578340281509135223925768192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1048236224043153006816816957332067035779438212557198736947387548317782339058710802254334847347358918338809827441839043000610854740112042335229023491194880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-286583618201291934782094412186426461300933494437100268976219422916448004678656535704146372444367314585024143840610129797434448781304 : Int) * 24504223419190589769743773028541826810428425748090360084484384246389717016956875896854580847081117571556593368770263342871422578340281509135223925768192 + (8220924703679459420297829181728602359997517586542138905701969675705121267062172371759879259366149930309373216979194513396396732842343499154501 : Int) * 802883968929697402039119124959959975419940261460267446189615459182658834837648955188223701863030576821150917764429374515850303810795) * (1048236224043153006816816957332067035779438212557198736947387548317782339058710802254334847347358918338809827441839043000610854740112042335229023491194880 : Int) = (-374160328464471796973279438621623732615255302961420863823389410378316191690653429852320448823423123548883662326508732714296828949224614291384955147123491 : Int) * 802883968929697402039119124959959975419940261460267446189615459182658834837648955188223701863030576821150917764429374515850303810795 * 24504223419190589769743773028541826810428425748090360084484384246389717016956875896854580847081117571556593368770263342871422578340281509135223925768192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082E2LogY) * q11EdgeS001G032082E2LogP6) / ((1 : Rat) - (q11EdgeS001G032082E2LogY ^ 2))))) = N3.frac (-374160328464471796973279438621623732615255302961420863823389410378316191690653429852320448823423123548883662326508732714296828949224614291384955147123491) (1048236224043153006816816957332067035779438212557198736947387548317782339058710802254334847347358918338809827441839043000610854740112042335229023491194880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1048236224043153006816816957332067035779438212557198736947387548317782339058710802254334847347358918338809827441839043000610854740112042335229023491194880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (769452041772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9434126016388377061351352615988603322014943913014788632526487934860041051528397220289013626126230265049288446976551387005497692661008381017061211420753920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-374160328464471796973279438621623732615255302961420863823389410378316191690653429852320448823423123548883662326508732714296828949224614291384955147123491 : Int) * 769452041772 + (1 : Int) * 1048236224043153006816816957332067035779438212557198736947387548317782339058710802254334847347358918338809827441839043000610854740112042335229023491194880) * (9434126016388377061351352615988603322014943913014788632526487934860041051528397220289013626126230265049288446976551387005497692661008381017061211420753920 : Int) = (-3367442956167985335820721239274847618944049138550040726270965003147786744906527828365272776363476590788543998809174651911769737536275527241134716513408059 : Int) * 1048236224043153006816816957332067035779438212557198736947387548317782339058710802254334847347358918338809827441839043000610854740112042335229023491194880 * 769452041772 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082E2LogY) * q11EdgeS001G032082E2LogP6) / ((1 : Rat) - (q11EdgeS001G032082E2LogY ^ 2))))) + ((q11EdgeS001G032082E2LogUp - q11EdgeS001G032082E2LogDown) / q11EdgeS001G032082E2LogDown)) = N3.frac (-3367442956167985335820721239274847618944049138550040726270965003147786744906527828365272776363476590788543998809174651911769737536275527241134716513408059) (9434126016388377061351352615988603322014943913014788632526487934860041051528397220289013626126230265049288446976551387005497692661008381017061211420753920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G032082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9434126016388377061351352615988603322014943913014788632526487934860041051528397220289013626126230265049288446976551387005497692661008381017061211420753920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (899708367956960397849211942290172893716329947759131301167153161512378792908515665081883776295302416329315991113333834362554330125904882528024788992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3367442956167985335820721239274847618944049138550040726270965003147786744906527828365272776363476590788543998809174651911769737536275527241134716513408059 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 9434126016388377061351352615988603322014943913014788632526487934860041051528397220289013626126230265049288446976551387005497692661008381017061211420753920) * (899708367956960397849211942290172893716329947759131301167153161512378792908515665081883776295302416329315991113333834362554330125904882528024788992000000000000000000000 : Int) = (-1568405023077168392961177269183425034900002618585723544948242272007570861651979477793349340513138498819507600459247052418098965353587405677043300025980371819871617872203 : Int) * 9434126016388377061351352615988603322014943913014788632526487934860041051528397220289013626126230265049288446976551387005497692661008381017061211420753920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082E2LogY) * q11EdgeS001G032082E2LogP6) / ((1 : Rat) - (q11EdgeS001G032082E2LogY ^ 2))))) + ((q11EdgeS001G032082E2LogUp - q11EdgeS001G032082E2LogDown) / q11EdgeS001G032082E2LogDown)) + ((q11EdgeS001G032082E2LogK : Rat) * L2.lo)) = N3.frac (-1568405023077168392961177269183425034900002618585723544948242272007570861651979477793349340513138498819507600459247052418098965353587405677043300025980371819871617872203) (899708367956960397849211942290172893716329947759131301167153161512378792908515665081883776295302416329315991113333834362554330125904882528024788992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (899708367956960397849211942290172893716329947759131301167153161512378792908515665081883776295302416329315991113333834362554330125904882528024788992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1916709482782 : Int) * 899708367956960397849211942290172893716329947759131301167153161512378792908515665081883776295302416329315991113333834362554330125904882528024788992000000000000000000000 ≤ (-1568405023682024203011268603906122407207491547431397372731923811111422676672287914360007748812155007427746052962439360855539844719119764651876346895734318769070733856437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 744645714870943581711279835366486098604799194953463494633762111040322234337985368780203827527650911188993362784698109651978387740273780929721755136568774626080234405888 rfl
  have hInt115 : (-1568405023682024203011268603906122407207491547431397372731923811111422676672287914360007748812155007427746052962439360855539844719119764651876346895734318769070733856437 : Int) * 1099511627776 < ((-1916709482782 : Int)+1) * 899708367956960397849211942290172893716329947759131301167153161512378792908515665081883776295302416329315991113333834362554330125904882528024788992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155062653086016816137932106923686795111530752805667806533391050472056558570530296301679948767651505140322628328635724710575942385631101598303033855431225373919765594111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082E2LogY) * q11EdgeS001G032082E2LogP6) / ((1 : Rat) - (q11EdgeS001G032082E2LogY ^ 2))))) + ((q11EdgeS001G032082E2LogK : Rat) * L2.hi))) = N3.frac (-1916709482782) 1099511627776 := root129_rdn_cert (-1916709482782 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (899708367956960397849211942290172893716329947759131301167153161512378792908515665081883776295302416329315991113333834362554330125904882528024788992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1916709482041 : Int)-1) * 899708367956960397849211942290172893716329947759131301167153161512378792908515665081883776295302416329315991113333834362554330125904882528024788992000000000000000000000 < (-1568405023077168392961177269183425034900002618585723544948242272007570861651979477793349340513138498819507600459247052418098965353587405677043300025980371819871617872203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6449704667232711719899939883602098726108935192684101017528036351391069028620445995078088744440023235396825331341016323108219790506691792241571771237969991425926889471 rfl
  have hInt119 : (-1568405023077168392961177269183425034900002618585723544948242272007570861651979477793349340513138498819507600459247052418098965353587405677043300025980371819871617872203 : Int) * 1099511627776 ≤ (-1916709482041 : Int) * 899708367956960397849211942290172893716329947759131301167153161512378792908515665081883776295302416329315991113333834362554330125904882528024788992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 893258663289727686129312002406570794990221012566447200149625125160987723879895219086805687550862393093919165781992818039446110335398190735783217220762030008574073110528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082E2LogY) * q11EdgeS001G032082E2LogP6) / ((1 : Rat) - (q11EdgeS001G032082E2LogY ^ 2))))) + ((q11EdgeS001G032082E2LogUp - q11EdgeS001G032082E2LogDown) / q11EdgeS001G032082E2LogDown)) + ((q11EdgeS001G032082E2LogK : Rat) * L2.lo))) = N3.frac (-1916709482041) 1099511627776 := root129_rup_cert (-1916709482041 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G032082E2LogPositive.lo = N3.frac (-958354741391) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G032082E2LogPositive.hi = N3.frac (-1916709482041) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1916709482782 : Int) * 549755813888 = (-958354741391 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082E2LogY) * q11EdgeS001G032082E2LogP6) / ((1 : Rat) - (q11EdgeS001G032082E2LogY ^ 2))))) + ((q11EdgeS001G032082E2LogK : Rat) * L2.hi))) = q11EdgeS001G032082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1916709482041 : Int) * 1099511627776 = (-1916709482041 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G032082E2LogY * q11EdgeS001G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082E2LogY) * q11EdgeS001G032082E2LogP6) / ((1 : Rat) - (q11EdgeS001G032082E2LogY ^ 2))))) + ((q11EdgeS001G032082E2LogUp - q11EdgeS001G032082E2LogDown) / q11EdgeS001G032082E2LogDown)) + ((q11EdgeS001G032082E2LogK : Rat) * L2.lo))) = q11EdgeS001G032082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G032082E2LogValue : QI := ⟨((-958354741391 : Rat) / 549755813888), ((-1916709482041 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082E2LogValue_exact : logI q11EdgeS001G032082E2LogArgument = q11EdgeS001G032082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082E2LogArgument q11EdgeS001G032082E2LogK q11EdgeS001G032082E2LogPositive q11EdgeS001G032082E2LogValue q11EdgeS001G032082E2LogK_exact q11EdgeS001G032082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082E2LogArgument = N3.frac (4400975094228345471439002831078296680597841) (25155165114707730163477834798061346025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25155165114707730163477834798061346025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25155165114707730163477834798061346024999999 rfl
  have hInt7 : (0 : Int) * 25155165114707730163477834798061346025000000 < (4400975094228345471439002831078296680597841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4400975094228345471439002831078296680597840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082E2LogPositive.lo = N3.frac (-958354741391) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G032082E2LogPositive.hi = N3.frac (-1916709482041) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G032082E2LogValue.lo = N3.frac (-958354741391) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G032082E2LogValue.hi = N3.frac (-1916709482041) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-958354741391 : Int) * 549755813888 = (-958354741391 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G032082E2LogPositive.lo = q11EdgeS001G032082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1916709482041 : Int) * 1099511627776 = (-1916709482041 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G032082E2LogPositive.hi = q11EdgeS001G032082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082E2AtanMagnitude : Rat := ((1998688005675014971529 : Rat) / 637354964050000000000)
def q11EdgeS001G032082E2AtanReduced : Rat := ((637354964050000000000 : Rat) / 1998688005675014971529)
def q11EdgeS001G032082E2AtanRatio : Rat := ((550731850524985028471 : Rat) / 8632106986750059886116)
def q11EdgeS001G032082E2AtanDown : Rat := ((70149278081 : Rat) / 1099511627776)
def q11EdgeS001G032082E2AtanUp : Rat := ((35074639041 : Rat) / 549755813888)
def q11EdgeS001G032082E2AtanIndex : Nat := 1
theorem q11EdgeS001G032082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082E2AtanArgument = q11EdgeS001G032082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082E2AtanArgument = N3.frac (1998688005675014971529) (637354964050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (0 : Int) * 637354964050000000000 ≤ (1998688005675014971529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1998688005675014971529 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082E2AtanMagnitude = N3.frac (1998688005675014971529) (637354964050000000000) := rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1998688005675014971529 : Int) * 637354964050000000000 = (1998688005675014971529 : Int) * 637354964050000000000 := rfl
  have hBridge11 : q11EdgeS001G032082E2AtanArgument = q11EdgeS001G032082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082E2AtanMagnitude = q11EdgeS001G032082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G032082E2AtanMagnitude = N3.frac (1998688005675014971529) (637354964050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (1 : Int) * 637354964050000000000 < (1998688005675014971529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1361333041625014971528 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1998688005675014971529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1998688005675014971529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 637354964050000000000 * (1998688005675014971529 : Int) = (637354964050000000000 : Int) * 1 * (1998688005675014971529 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082E2AtanMagnitude) = N3.frac (637354964050000000000) (1998688005675014971529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082E2AtanReduced = N3.frac (637354964050000000000) (1998688005675014971529) := rfl
  have hInt14 : (1998688005675014971529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1998688005675014971529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (637354964050000000000 : Int) * 1998688005675014971529 = (637354964050000000000 : Int) * 1998688005675014971529 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082E2AtanMagnitude) = q11EdgeS001G032082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082E2AtanIndex_exact : atIdx q11EdgeS001G032082E2AtanReduced = q11EdgeS001G032082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G032082E2AtanReduced = N3.frac (637354964050000000000) (1998688005675014971529) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1998688005675014971529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1998688005675014971528 rfl
  have hInt12 : (1 : Int) * 1998688005675014971529 ≤ (637354964050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3100151706724985028471 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G032082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1998688005675014971529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1998688005675014971528 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (637354964050000000000 : Int) * 8 < (3 : Int) * 1998688005675014971529 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897224304625044914586 rfl
  have hBridge25 : q11EdgeS001G032082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G032082E2AtanIndex]
theorem q11EdgeS001G032082E2AtanRatio_exact : (q11EdgeS001G032082E2AtanReduced - (q11EdgeS001G032082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082E2AtanReduced * ((q11EdgeS001G032082E2AtanIndex : Rat) / 4)) = q11EdgeS001G032082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G032082E2AtanReduced = N3.frac (637354964050000000000) (1998688005675014971529) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G032082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G032082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G032082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1998688005675014971529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7994752022700059886116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((637354964050000000000 : Int) * 4 - (1 : Int) * 1998688005675014971529) * (7994752022700059886116 : Int) = (550731850524985028471 : Int) * 1998688005675014971529 * 4 := rfl
  have hBridge16 : (q11EdgeS001G032082E2AtanReduced - ((q11EdgeS001G032082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (550731850524985028471) (7994752022700059886116) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1998688005675014971529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1998688005675014971529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637354964050000000000 : Int) * (1 : Int) * (1998688005675014971529 : Int) = (159338741012500000000 : Int) * 1998688005675014971529 * 4 := rfl
  have hBridge22 : (q11EdgeS001G032082E2AtanReduced * ((q11EdgeS001G032082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (159338741012500000000) (1998688005675014971529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1998688005675014971529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1998688005675014971529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1998688005675014971529 + (159338741012500000000 : Int) * 1) * (1998688005675014971529 : Int) = (2158026746687514971529 : Int) * 1 * 1998688005675014971529 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082E2AtanReduced * ((q11EdgeS001G032082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2158026746687514971529) (1998688005675014971529) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7994752022700059886116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1998688005675014971529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8632106986750059886116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2158026746687514971529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (550731850524985028471 : Int) * 1998688005675014971529 * (8632106986750059886116 : Int) = (550731850524985028471 : Int) * 7994752022700059886116 * (2158026746687514971529 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082E2AtanReduced - ((q11EdgeS001G032082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082E2AtanReduced * ((q11EdgeS001G032082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (550731850524985028471) (8632106986750059886116) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082E2AtanRatio = N3.frac (550731850524985028471) (8632106986750059886116) := rfl
  have hInt35 : (8632106986750059886116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8632106986750059886116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (550731850524985028471 : Int) * 8632106986750059886116 = (550731850524985028471 : Int) * 8632106986750059886116 := rfl
  have hBridge38 : ((q11EdgeS001G032082E2AtanReduced - ((q11EdgeS001G032082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082E2AtanReduced * ((q11EdgeS001G032082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082E2AtanDown_exact : rdn q11EdgeS001G032082E2AtanRatio = q11EdgeS001G032082E2AtanDown := by
  have hBridge1 : q11EdgeS001G032082E2AtanRatio = N3.frac (550731850524985028471) (8632106986750059886116) := rfl
  have hInt2 : 0 < (8632106986750059886116 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70149278081 : Int) * 8632106986750059886116 ≤ (550731850524985028471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342075417624439387100 rfl
  have hInt4 : (550731850524985028471 : Int) * 1099511627776 < ((70149278081 : Int)+1) * 8632106986750059886116 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8290031569125620499015 rfl
  have hBridge5 : (rdn q11EdgeS001G032082E2AtanRatio) = N3.frac (70149278081) 1099511627776 := root129_rdn_cert (70149278081 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082E2AtanDown = N3.frac (70149278081) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70149278081 : Int) * 1099511627776 = (70149278081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082E2AtanRatio) = q11EdgeS001G032082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082E2AtanUp_exact : rup q11EdgeS001G032082E2AtanRatio = q11EdgeS001G032082E2AtanUp := by
  have hBridge1 : q11EdgeS001G032082E2AtanRatio = N3.frac (550731850524985028471) (8632106986750059886116) := rfl
  have hInt2 : 0 < (8632106986750059886116 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70149278082 : Int)-1) * 8632106986750059886116 < (550731850524985028471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342075417624439387099 rfl
  have hInt4 : (550731850524985028471 : Int) * 1099511627776 ≤ (70149278082 : Int) * 8632106986750059886116 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8290031569125620499016 rfl
  have hBridge5 : (rup q11EdgeS001G032082E2AtanRatio) = N3.frac (70149278082) 1099511627776 := root129_rup_cert (70149278082 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082E2AtanUp = N3.frac (35074639041) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70149278082 : Int) * 549755813888 = (35074639041 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082E2AtanRatio) = q11EdgeS001G032082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082E2AtanH0 : Rat := ((8935385159029439917001534855305359427412710007446435277839181436613858952952826009626398847225580990520633239613228389980613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G032082E2AtanH1 : Rat := ((2461057190690218241672307704547322221742065842220879923132014939138882356293908398008801848947541307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G032082E2AtanH2 : Rat := ((1220876241580791811950459862098874994929293815586179178440373384251838077893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G032082E2AtanH3 : Rat := ((144232112459157136814071109741271883053773464525375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G032082E2AtanH4 : Rat := ((13253895724823351718384887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G032082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082E2AtanP1 : Rat := ((4920921215285467042561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G032082E2AtanP2 : Rat := ((24215465607046597876924957095618523785438721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G032082E2AtanP3 : Rat := ((119162398443731174337215183192436366209765542327443841199764404481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G032082E2AtanP4 : Rat := ((586388774566056657021073206299935859685755041421186197206431369026504434972150446115841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G032082E2AtanP5 : Rat := ((2885572961167355291693318972965198109523615740011202466793103936369053654270857703138406452717860919883308801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G032082E2AtanP6 : Rat := ((14199677202862545799654598821124080090847459255632225310390905621383301387359500302946987909836002388184916240578320339648572879361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G032082E2AtanH6_exact : hsum (-q11EdgeS001G032082E2AtanDown ^ 2) 6 0 = q11EdgeS001G032082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G032082E2AtanDown = N3.frac (70149278081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70149278081 : Int) * (70149278081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4920921215285467042561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E2AtanDown ^ 2) = (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) := pow_two q11EdgeS001G032082E2AtanDown
  have hBridge8 : (q11EdgeS001G032082E2AtanDown ^ 2) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082E2AtanDown ^ 2)) = N3.frac (-4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082E2AtanH5_exact : hsum (-q11EdgeS001G032082E2AtanDown ^ 2) 5 1 = q11EdgeS001G032082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G032082E2AtanDown = N3.frac (70149278081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70149278081 : Int) * (70149278081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4920921215285467042561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E2AtanDown ^ 2) = (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) := pow_two q11EdgeS001G032082E2AtanDown
  have hBridge8 : (q11EdgeS001G032082E2AtanDown ^ 2) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082E2AtanDown ^ 2)) = N3.frac (-4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4920921215285467042561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH6)) = q11EdgeS001G032082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082E2AtanDown ^ 2) 5 0 q11EdgeS001G032082E2AtanH6 q11EdgeS001G032082E2AtanH5 q11EdgeS001G032082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_71819a923e3e7d61 : q11EdgeS001G032082E2AtanH4 = N3.frac (13253895724823351718384887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E2AtanH4_exact : hsum (-q11EdgeS001G032082E2AtanDown ^ 2) 4 2 = q11EdgeS001G032082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G032082E2AtanDown = N3.frac (70149278081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70149278081 : Int) * (70149278081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4920921215285467042561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E2AtanDown ^ 2) = (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) := pow_two q11EdgeS001G032082E2AtanDown
  have hBridge8 : (q11EdgeS001G032082E2AtanDown ^ 2) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082E2AtanDown ^ 2)) = N3.frac (-4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082E2AtanH4 = N3.frac (13253895724823351718384887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_71819a923e3e7d61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4920921215285467042561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4920921215285467042561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH5) = N3.frac (-4920921215285467042561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4920921215285467042561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13253895724823351718384887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH5)) = N3.frac (13253895724823351718384887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13253895724823351718384887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13253895724823351718384887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH5)) = q11EdgeS001G032082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082E2AtanDown ^ 2) 4 1 q11EdgeS001G032082E2AtanH5 q11EdgeS001G032082E2AtanH4 q11EdgeS001G032082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5b04c8c97fa4348e : q11EdgeS001G032082E2AtanH3 = N3.frac (144232112459157136814071109741271883053773464525375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E2AtanH3_exact : hsum (-q11EdgeS001G032082E2AtanDown ^ 2) 3 3 = q11EdgeS001G032082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G032082E2AtanDown = N3.frac (70149278081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70149278081 : Int) * (70149278081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4920921215285467042561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E2AtanDown ^ 2) = (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) := pow_two q11EdgeS001G032082E2AtanDown
  have hBridge8 : (q11EdgeS001G032082E2AtanDown ^ 2) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082E2AtanDown ^ 2)) = N3.frac (-4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082E2AtanH3 = N3.frac (144232112459157136814071109741271883053773464525375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b04c8c97fa4348e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082E2AtanH4 = N3.frac (13253895724823351718384887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_71819a923e3e7d61
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4920921215285467042561 : Int) * (13253895724823351718384887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-65221376657464584013384099662876556023408175607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH4) = N3.frac (-65221376657464584013384099662876556023408175607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-65221376657464584013384099662876556023408175607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144232112459157136814071109741271883053773464525375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH4)) = N3.frac (144232112459157136814071109741271883053773464525375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144232112459157136814071109741271883053773464525375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144232112459157136814071109741271883053773464525375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH4)) = q11EdgeS001G032082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082E2AtanDown ^ 2) 3 2 q11EdgeS001G032082E2AtanH4 q11EdgeS001G032082E2AtanH3 q11EdgeS001G032082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_72a1eaf2f00e8493 : q11EdgeS001G032082E2AtanH2 = N3.frac (1220876241580791811950459862098874994929293815586179178440373384251838077893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E2AtanH2_exact : hsum (-q11EdgeS001G032082E2AtanDown ^ 2) 2 4 = q11EdgeS001G032082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G032082E2AtanDown = N3.frac (70149278081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70149278081 : Int) * (70149278081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4920921215285467042561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E2AtanDown ^ 2) = (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) := pow_two q11EdgeS001G032082E2AtanDown
  have hBridge8 : (q11EdgeS001G032082E2AtanDown ^ 2) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082E2AtanDown ^ 2)) = N3.frac (-4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082E2AtanH2 = N3.frac (1220876241580791811950459862098874994929293815586179178440373384251838077893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_72a1eaf2f00e8493
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082E2AtanH3 = N3.frac (144232112459157136814071109741271883053773464525375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b04c8c97fa4348e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4920921215285467042561 : Int) * (144232112459157136814071109741271883053773464525375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-709754862125705690153061183193507307830504989724951907579942648789485375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH3) = N3.frac (-709754862125705690153061183193507307830504989724951907579942648789485375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-709754862125705690153061183193507307830504989724951907579942648789485375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220876241580791811950459862098874994929293815586179178440373384251838077893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH3)) = N3.frac (1220876241580791811950459862098874994929293815586179178440373384251838077893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220876241580791811950459862098874994929293815586179178440373384251838077893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220876241580791811950459862098874994929293815586179178440373384251838077893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH3)) = q11EdgeS001G032082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082E2AtanDown ^ 2) 2 3 q11EdgeS001G032082E2AtanH3 q11EdgeS001G032082E2AtanH2 q11EdgeS001G032082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_15e842ec26ccc74e : q11EdgeS001G032082E2AtanH1 = N3.frac (2461057190690218241672307704547322221742065842220879923132014939138882356293908398008801848947541307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E2AtanH1_exact : hsum (-q11EdgeS001G032082E2AtanDown ^ 2) 1 5 = q11EdgeS001G032082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G032082E2AtanDown = N3.frac (70149278081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70149278081 : Int) * (70149278081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4920921215285467042561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E2AtanDown ^ 2) = (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) := pow_two q11EdgeS001G032082E2AtanDown
  have hBridge8 : (q11EdgeS001G032082E2AtanDown ^ 2) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082E2AtanDown ^ 2)) = N3.frac (-4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082E2AtanH1 = N3.frac (2461057190690218241672307704547322221742065842220879923132014939138882356293908398008801848947541307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_15e842ec26ccc74e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082E2AtanH2 = N3.frac (1220876241580791811950459862098874994929293815586179178440373384251838077893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_72a1eaf2f00e8493
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4920921215285467042561 : Int) * (1220876241580791811950459862098874994929293815586179178440373384251838077893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6007835798432903493942366078510470624057881101054026156818117895781426982731437267719361464203973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH2) = N3.frac (-6007835798432903493942366078510470624057881101054026156818117895781426982731437267719361464203973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6007835798432903493942366078510470624057881101054026156818117895781426982731437267719361464203973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461057190690218241672307704547322221742065842220879923132014939138882356293908398008801848947541307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH2)) = N3.frac (2461057190690218241672307704547322221742065842220879923132014939138882356293908398008801848947541307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461057190690218241672307704547322221742065842220879923132014939138882356293908398008801848947541307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461057190690218241672307704547322221742065842220879923132014939138882356293908398008801848947541307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH2)) = q11EdgeS001G032082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082E2AtanDown ^ 2) 1 4 q11EdgeS001G032082E2AtanH2 q11EdgeS001G032082E2AtanH1 q11EdgeS001G032082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1c87cb9607542897 : q11EdgeS001G032082E2AtanH0 = N3.frac (8935385159029439917001534855305359427412710007446435277839181436613858952952826009626398847225580990520633239613228389980613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E2AtanH0_exact : hsum (-q11EdgeS001G032082E2AtanDown ^ 2) 0 6 = q11EdgeS001G032082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G032082E2AtanDown = N3.frac (70149278081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70149278081 : Int) * (70149278081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4920921215285467042561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E2AtanDown ^ 2) = (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) := pow_two q11EdgeS001G032082E2AtanDown
  have hBridge8 : (q11EdgeS001G032082E2AtanDown ^ 2) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082E2AtanDown ^ 2)) = N3.frac (-4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082E2AtanH0 = N3.frac (8935385159029439917001534855305359427412710007446435277839181436613858952952826009626398847225580990520633239613228389980613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c87cb9607542897
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082E2AtanH1 = N3.frac (2461057190690218241672307704547322221742065842220879923132014939138882356293908398008801848947541307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_15e842ec26ccc74e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4920921215285467042561 : Int) * (2461057190690218241672307704547322221742065842220879923132014939138882356293908398008801848947541307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-12110668541698346156225075685076717139720564706824194119053233799485057335528729765322301890096595404771251272341674567227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH1) = N3.frac (-12110668541698346156225075685076717139720564706824194119053233799485057335528729765322301890096595404771251272341674567227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-12110668541698346156225075685076717139720564706824194119053233799485057335528729765322301890096595404771251272341674567227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935385159029439917001534855305359427412710007446435277839181436613858952952826009626398847225580990520633239613228389980613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH1)) = N3.frac (8935385159029439917001534855305359427412710007446435277839181436613858952952826009626398847225580990520633239613228389980613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935385159029439917001534855305359427412710007446435277839181436613858952952826009626398847225580990520633239613228389980613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935385159029439917001534855305359427412710007446435277839181436613858952952826009626398847225580990520633239613228389980613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082E2AtanDown ^ 2)) * q11EdgeS001G032082E2AtanH1)) = q11EdgeS001G032082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082E2AtanDown ^ 2) 0 5 q11EdgeS001G032082E2AtanH1 q11EdgeS001G032082E2AtanH0 q11EdgeS001G032082E2AtanH1_exact hBridge33
theorem q11EdgeS001G032082E2AtanP0_exact : (q11EdgeS001G032082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G032082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0bed6c762c0eb0d1 : q11EdgeS001G032082E2AtanP1 = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E2AtanP1_exact : (q11EdgeS001G032082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G032082E2AtanP1 = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0bed6c762c0eb0d1
  have hBridge2 : q11EdgeS001G032082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082E2AtanDown = N3.frac (70149278081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70149278081 : Int) * (70149278081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4920921215285467042561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E2AtanDown ^ 2) = (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) := pow_two q11EdgeS001G032082E2AtanDown
  have hBridge10 : (q11EdgeS001G032082E2AtanDown ^ 2) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4920921215285467042561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4920921215285467042561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082E2AtanP0 * (q11EdgeS001G032082E2AtanDown ^ 2)) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4920921215285467042561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4920921215285467042561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082E2AtanP0 * (q11EdgeS001G032082E2AtanDown ^ 2)) = q11EdgeS001G032082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E2AtanDown ^ 2) 0 q11EdgeS001G032082E2AtanP0 q11EdgeS001G032082E2AtanP1 q11EdgeS001G032082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a5816dd84f809edb : q11EdgeS001G032082E2AtanP2 = N3.frac (24215465607046597876924957095618523785438721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E2AtanP2_exact : (q11EdgeS001G032082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G032082E2AtanP2 = N3.frac (24215465607046597876924957095618523785438721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a5816dd84f809edb
  have hBridge2 : q11EdgeS001G032082E2AtanP1 = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0bed6c762c0eb0d1
  have hBridge3 : q11EdgeS001G032082E2AtanDown = N3.frac (70149278081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70149278081 : Int) * (70149278081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4920921215285467042561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E2AtanDown ^ 2) = (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) := pow_two q11EdgeS001G032082E2AtanDown
  have hBridge10 : (q11EdgeS001G032082E2AtanDown ^ 2) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4920921215285467042561 : Int) * (4920921215285467042561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (24215465607046597876924957095618523785438721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082E2AtanP1 * (q11EdgeS001G032082E2AtanDown ^ 2)) = N3.frac (24215465607046597876924957095618523785438721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24215465607046597876924957095618523785438721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (24215465607046597876924957095618523785438721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082E2AtanP1 * (q11EdgeS001G032082E2AtanDown ^ 2)) = q11EdgeS001G032082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E2AtanDown ^ 2) 1 q11EdgeS001G032082E2AtanP1 q11EdgeS001G032082E2AtanP2 q11EdgeS001G032082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2663ebc5de4d341d : q11EdgeS001G032082E2AtanP3 = N3.frac (119162398443731174337215183192436366209765542327443841199764404481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E2AtanP3_exact : (q11EdgeS001G032082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G032082E2AtanP3 = N3.frac (119162398443731174337215183192436366209765542327443841199764404481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2663ebc5de4d341d
  have hBridge2 : q11EdgeS001G032082E2AtanP2 = N3.frac (24215465607046597876924957095618523785438721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a5816dd84f809edb
  have hBridge3 : q11EdgeS001G032082E2AtanDown = N3.frac (70149278081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70149278081 : Int) * (70149278081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4920921215285467042561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E2AtanDown ^ 2) = (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) := pow_two q11EdgeS001G032082E2AtanDown
  have hBridge10 : (q11EdgeS001G032082E2AtanDown ^ 2) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24215465607046597876924957095618523785438721 : Int) * (4920921215285467042561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (119162398443731174337215183192436366209765542327443841199764404481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082E2AtanP2 * (q11EdgeS001G032082E2AtanDown ^ 2)) = N3.frac (119162398443731174337215183192436366209765542327443841199764404481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119162398443731174337215183192436366209765542327443841199764404481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (119162398443731174337215183192436366209765542327443841199764404481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082E2AtanP2 * (q11EdgeS001G032082E2AtanDown ^ 2)) = q11EdgeS001G032082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E2AtanDown ^ 2) 2 q11EdgeS001G032082E2AtanP2 q11EdgeS001G032082E2AtanP3 q11EdgeS001G032082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e23f29f63d3458a3 : q11EdgeS001G032082E2AtanP4 = N3.frac (586388774566056657021073206299935859685755041421186197206431369026504434972150446115841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E2AtanP4_exact : (q11EdgeS001G032082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G032082E2AtanP4 = N3.frac (586388774566056657021073206299935859685755041421186197206431369026504434972150446115841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e23f29f63d3458a3
  have hBridge2 : q11EdgeS001G032082E2AtanP3 = N3.frac (119162398443731174337215183192436366209765542327443841199764404481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2663ebc5de4d341d
  have hBridge3 : q11EdgeS001G032082E2AtanDown = N3.frac (70149278081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70149278081 : Int) * (70149278081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4920921215285467042561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E2AtanDown ^ 2) = (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) := pow_two q11EdgeS001G032082E2AtanDown
  have hBridge10 : (q11EdgeS001G032082E2AtanDown ^ 2) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119162398443731174337215183192436366209765542327443841199764404481 : Int) * (4920921215285467042561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (586388774566056657021073206299935859685755041421186197206431369026504434972150446115841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082E2AtanP3 * (q11EdgeS001G032082E2AtanDown ^ 2)) = N3.frac (586388774566056657021073206299935859685755041421186197206431369026504434972150446115841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (586388774566056657021073206299935859685755041421186197206431369026504434972150446115841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (586388774566056657021073206299935859685755041421186197206431369026504434972150446115841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082E2AtanP3 * (q11EdgeS001G032082E2AtanDown ^ 2)) = q11EdgeS001G032082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E2AtanDown ^ 2) 3 q11EdgeS001G032082E2AtanP3 q11EdgeS001G032082E2AtanP4 q11EdgeS001G032082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ce446b42696c69e3 : q11EdgeS001G032082E2AtanP5 = N3.frac (2885572961167355291693318972965198109523615740011202466793103936369053654270857703138406452717860919883308801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E2AtanP5_exact : (q11EdgeS001G032082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G032082E2AtanP5 = N3.frac (2885572961167355291693318972965198109523615740011202466793103936369053654270857703138406452717860919883308801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce446b42696c69e3
  have hBridge2 : q11EdgeS001G032082E2AtanP4 = N3.frac (586388774566056657021073206299935859685755041421186197206431369026504434972150446115841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e23f29f63d3458a3
  have hBridge3 : q11EdgeS001G032082E2AtanDown = N3.frac (70149278081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70149278081 : Int) * (70149278081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4920921215285467042561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E2AtanDown ^ 2) = (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) := pow_two q11EdgeS001G032082E2AtanDown
  have hBridge10 : (q11EdgeS001G032082E2AtanDown ^ 2) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (586388774566056657021073206299935859685755041421186197206431369026504434972150446115841 : Int) * (4920921215285467042561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2885572961167355291693318972965198109523615740011202466793103936369053654270857703138406452717860919883308801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082E2AtanP4 * (q11EdgeS001G032082E2AtanDown ^ 2)) = N3.frac (2885572961167355291693318972965198109523615740011202466793103936369053654270857703138406452717860919883308801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2885572961167355291693318972965198109523615740011202466793103936369053654270857703138406452717860919883308801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2885572961167355291693318972965198109523615740011202466793103936369053654270857703138406452717860919883308801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082E2AtanP4 * (q11EdgeS001G032082E2AtanDown ^ 2)) = q11EdgeS001G032082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E2AtanDown ^ 2) 4 q11EdgeS001G032082E2AtanP4 q11EdgeS001G032082E2AtanP5 q11EdgeS001G032082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3b1011b806f08722 : q11EdgeS001G032082E2AtanP6 = N3.frac (14199677202862545799654598821124080090847459255632225310390905621383301387359500302946987909836002388184916240578320339648572879361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E2AtanP6_exact : (q11EdgeS001G032082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G032082E2AtanP6 = N3.frac (14199677202862545799654598821124080090847459255632225310390905621383301387359500302946987909836002388184916240578320339648572879361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3b1011b806f08722
  have hBridge2 : q11EdgeS001G032082E2AtanP5 = N3.frac (2885572961167355291693318972965198109523615740011202466793103936369053654270857703138406452717860919883308801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce446b42696c69e3
  have hBridge3 : q11EdgeS001G032082E2AtanDown = N3.frac (70149278081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70149278081 : Int) * (70149278081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4920921215285467042561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E2AtanDown ^ 2) = (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanDown) := pow_two q11EdgeS001G032082E2AtanDown
  have hBridge10 : (q11EdgeS001G032082E2AtanDown ^ 2) = N3.frac (4920921215285467042561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2885572961167355291693318972965198109523615740011202466793103936369053654270857703138406452717860919883308801 : Int) * (4920921215285467042561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14199677202862545799654598821124080090847459255632225310390905621383301387359500302946987909836002388184916240578320339648572879361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082E2AtanP5 * (q11EdgeS001G032082E2AtanDown ^ 2)) = N3.frac (14199677202862545799654598821124080090847459255632225310390905621383301387359500302946987909836002388184916240578320339648572879361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14199677202862545799654598821124080090847459255632225310390905621383301387359500302946987909836002388184916240578320339648572879361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14199677202862545799654598821124080090847459255632225310390905621383301387359500302946987909836002388184916240578320339648572879361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082E2AtanP5 * (q11EdgeS001G032082E2AtanDown ^ 2)) = q11EdgeS001G032082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E2AtanDown ^ 2) 5 q11EdgeS001G032082E2AtanP5 q11EdgeS001G032082E2AtanP6 q11EdgeS001G032082E2AtanP5_exact hBridge19
def q11EdgeS001G032082E2AtanSeries : QI := ⟨((9850981169047138629416884181107747104918282373626826541458010861152271708854840017344889468350941794706633342937905762559906141781019277044050382011750002186999 : Rat) / (45045 * 2 ^ 520)), ((9850981169187764695818804065974284572747253072817420241141299056982037064866333214874156568892028508738879249603458541427391498559654808837857415414678125815049 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G032082E2AtanShifted : QI := ⟨((4551670219644687115586897806358648110618244774424773749961977598553739381458918697916329483759960774649082328024500329923550564924578974665086905966496275868099092646040003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4551670219658098262390862869021451835139913248687508645396852124475057487936433613768712133490379373863646327742131479148445819929963876383616530271494231175924886589862223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G032082E2AtanPositive : QI := ⟨((18609702758802398667582105758843946621789519565244417912490930202197559666248268038839893814209507977623030498255721615261783395529768219023487241707120712967560033142283789127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18609702758815809814459795761473091201578560104453952409831604048600882699446920384530221637369450859499952948627762940866109495878416092441321961672673372040429418848737729721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G032082E2AtanValue : QI := ⟨((1387697608305 : Rat) / 1099511627776), ((1387697608307 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8b9af2db1fb43ee1 : q11EdgeS001G032082E2AtanSeries.lo = N3.frac (9850981169047138629416884181107747104918282373626826541458010861152271708854840017344889468350941794706633342937905762559906141781019277044050382011750002186999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0de1e6e4ac8132a9 : q11EdgeS001G032082E2AtanSeries.hi = N3.frac (9850981169187764695818804065974284572747253072817420241141299056982037064866333214874156568892028508738879249603458541427391498559654808837857415414678125815049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E2AtanSeries_exact : atser q11EdgeS001G032082E2AtanRatio = q11EdgeS001G032082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082E2AtanRatio q11EdgeS001G032082E2AtanDown q11EdgeS001G032082E2AtanUp q11EdgeS001G032082E2AtanH0 q11EdgeS001G032082E2AtanP6 q11EdgeS001G032082E2AtanSeries
    q11EdgeS001G032082E2AtanDown_exact q11EdgeS001G032082E2AtanUp_exact q11EdgeS001G032082E2AtanH0_exact q11EdgeS001G032082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082E2AtanDown = N3.frac (70149278081) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G032082E2AtanUp = N3.frac (35074639041) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G032082E2AtanH0 = N3.frac (8935385159029439917001534855305359427412710007446435277839181436613858952952826009626398847225580990520633239613228389980613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c87cb9607542897
  have hBridge7 : q11EdgeS001G032082E2AtanP6 = N3.frac (14199677202862545799654598821124080090847459255632225310390905621383301387359500302946987909836002388184916240578320339648572879361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3b1011b806f08722
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (70149278081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70149278081 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (70149278081 : Int) * (8935385159029439917001534855305359427412710007446435277839181436613858952952826009626398847225580990520633239613228389980613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (626810818281596588803422228268629756643229128666171569017309235394438666709199287824091835652645116240819326093840263214913935535843653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanH0) = N3.frac (626810818281596588803422228268629756643229128666171569017309235394438666709199287824091835652645116240819326093840263214913935535843653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (70149278081 : Int) * (14199677202862545799654598821124080090847459255632225310390905621383301387359500302946987909836002388184916240578320339648572879361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (996097104764040974519568966453527871298174162275662238763458177247843308911714685068631998688430686634163798210021689765906108729089654586241 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanP6) = N3.frac (996097104764040974519568966453527871298174162275662238763458177247843308911714685068631998688430686634163798210021689765906108729089654586241) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (996097104764040974519568966453527871298174162275662238763458177247843308911714685068631998688430686634163798210021689765906108729089654586241 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (996097104764040974519568966453527871298174162275662238763458177247843308911714685068631998688430686634163798210021689765906108729089654586241 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanP6) / (13 : Rat)) = N3.frac (996097104764040974519568966453527871298174162275662238763458177247843308911714685068631998688430686634163798210021689765906108729089654586241) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((626810818281596588803422228268629756643229128666171569017309235394438666709199287824091835652645116240819326093840263214913935535843653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (996097104764040974519568966453527871298174162275662238763458177247843308911714685068631998688430686634163798210021689765906108729089654586241 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9850981169047138629416884181107747104918282373626826541458010861152271708854840017344889468350941794706633342937905762559906141781019277044050382011750002186999 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanH0) - ((q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanP6) / (13 : Rat))) = N3.frac (9850981169047138629416884181107747104918282373626826541458010861152271708854840017344889468350941794706633342937905762559906141781019277044050382011750002186999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((626810818281596588803422228268629756643229128666171569017309235394438666709199287824091835652645116240819326093840263214913935535843653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (996097104764040974519568966453527871298174162275662238763458177247843308911714685068631998688430686634163798210021689765906108729089654586241 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9850981169047145532369820195911700525531219896574974637804955431491586339620008344899020226533709320326384253762564137315027737231329354773383874603056284837129 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanH0) + ((q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanP6) / (13 : Rat))) = N3.frac (9850981169047145532369820195911700525531219896574974637804955431491586339620008344899020226533709320326384253762564137315027737231329354773383874603056284837129) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35074639041 : Int) * 1099511627776 - (70149278081 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G032082E2AtanUp - q11EdgeS001G032082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9850981169047145532369820195911700525531219896574974637804955431491586339620008344899020226533709320326384253762564137315027737231329354773383874603056284837129 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9850981169187764695818804065974284572747253072817420241141299056982037064866333214874156568892028508738879249603458541427391498559654808837857415414678125815049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanH0) + ((q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G032082E2AtanUp - q11EdgeS001G032082E2AtanDown)) = N3.frac (9850981169187764695818804065974284572747253072817420241141299056982037064866333214874156568892028508738879249603458541427391498559654808837857415414678125815049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082E2AtanSeries.lo = N3.frac (9850981169047138629416884181107747104918282373626826541458010861152271708854840017344889468350941794706633342937905762559906141781019277044050382011750002186999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b9af2db1fb43ee1
  have hBridge52 : q11EdgeS001G032082E2AtanSeries.hi = N3.frac (9850981169187764695818804065974284572747253072817420241141299056982037064866333214874156568892028508738879249603458541427391498559654808837857415414678125815049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0de1e6e4ac8132a9
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9850981169047138629416884181107747104918282373626826541458010861152271708854840017344889468350941794706633342937905762559906141781019277044050382011750002186999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9850981169047138629416884181107747104918282373626826541458010861152271708854840017344889468350941794706633342937905762559906141781019277044050382011750002186999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanH0) - ((q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanP6) / (13 : Rat))) = q11EdgeS001G032082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9850981169187764695818804065974284572747253072817420241141299056982037064866333214874156568892028508738879249603458541427391498559654808837857415414678125815049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9850981169187764695818804065974284572747253072817420241141299056982037064866333214874156568892028508738879249603458541427391498559654808837857415414678125815049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanH0) + ((q11EdgeS001G032082E2AtanDown * q11EdgeS001G032082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G032082E2AtanUp - q11EdgeS001G032082E2AtanDown)) = q11EdgeS001G032082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_17e2716fefb11ada : q11EdgeS001G032082E2AtanShifted.lo = N3.frac (4551670219644687115586897806358648110618244774424773749961977598553739381458918697916329483759960774649082328024500329923550564924578974665086905966496275868099092646040003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4b3f8ceb14ec12b : q11EdgeS001G032082E2AtanShifted.hi = N3.frac (4551670219658098262390862869021451835139913248687508645396852124475057487936433613768712133490379373863646327742131479148445819929963876383616530271494231175924886589862223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E2AtanShifted_exact : atanS q11EdgeS001G032082E2AtanReduced = q11EdgeS001G032082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082E2AtanReduced q11EdgeS001G032082E2AtanRatio q11EdgeS001G032082E2AtanIndex q11EdgeS001G032082E2AtanSeries q11EdgeS001G032082E2AtanShifted
    q11EdgeS001G032082E2AtanIndex_exact q11EdgeS001G032082E2AtanRatio_exact q11EdgeS001G032082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G032082E2AtanSeries.lo = N3.frac (9850981169047138629416884181107747104918282373626826541458010861152271708854840017344889468350941794706633342937905762559906141781019277044050382011750002186999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b9af2db1fb43ee1
  have hBridge9 : q11EdgeS001G032082E2AtanSeries.hi = N3.frac (9850981169187764695818804065974284572747253072817420241141299056982037064866333214874156568892028508738879249603458541427391498559654808837857415414678125815049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0de1e6e4ac8132a9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9850981169047138629416884181107747104918282373626826541458010861152271708854840017344889468350941794706633342937905762559906141781019277044050382011750002186999 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4551670219644687115586897806358648110618244774424773749961977598553739381458918697916329483759960774649082328024500329923550564924578974665086905966496275868099092646040003399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G032082E2AtanSeries.lo) = N3.frac (4551670219644687115586897806358648110618244774424773749961977598553739381458918697916329483759960774649082328024500329923550564924578974665086905966496275868099092646040003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9850981169187764695818804065974284572747253072817420241141299056982037064866333214874156568892028508738879249603458541427391498559654808837857415414678125815049 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4551670219658098262390862869021451835139913248687508645396852124475057487936433613768712133490379373863646327742131479148445819929963876383616530271494231175924886589862223033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G032082E2AtanSeries.hi) = N3.frac (4551670219658098262390862869021451835139913248687508645396852124475057487936433613768712133490379373863646327742131479148445819929963876383616530271494231175924886589862223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G032082E2AtanShifted.lo = N3.frac (4551670219644687115586897806358648110618244774424773749961977598553739381458918697916329483759960774649082328024500329923550564924578974665086905966496275868099092646040003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17e2716fefb11ada
  have hBridge21 : q11EdgeS001G032082E2AtanShifted.hi = N3.frac (4551670219658098262390862869021451835139913248687508645396852124475057487936433613768712133490379373863646327742131479148445819929963876383616530271494231175924886589862223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4b3f8ceb14ec12b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4551670219644687115586897806358648110618244774424773749961977598553739381458918697916329483759960774649082328024500329923550564924578974665086905966496275868099092646040003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4551670219644687115586897806358648110618244774424773749961977598553739381458918697916329483759960774649082328024500329923550564924578974665086905966496275868099092646040003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G032082E2AtanSeries.lo) = q11EdgeS001G032082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4551670219658098262390862869021451835139913248687508645396852124475057487936433613768712133490379373863646327742131479148445819929963876383616530271494231175924886589862223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4551670219658098262390862869021451835139913248687508645396852124475057487936433613768712133490379373863646327742131479148445819929963876383616530271494231175924886589862223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G032082E2AtanSeries.hi) = q11EdgeS001G032082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G032082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c10f1764708c4141 : q11EdgeS001G032082E2AtanPositive.lo = N3.frac (18609702758802398667582105758843946621789519565244417912490930202197559666248268038839893814209507977623030498255721615261783395529768219023487241707120712967560033142283789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce0ec33a3d49f7f0 : q11EdgeS001G032082E2AtanPositive.hi = N3.frac (18609702758815809814459795761473091201578560104453952409831604048600882699446920384530221637369450859499952948627762940866109495878416092441321961672673372040429418848737729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E2AtanPositive_exact : atanP q11EdgeS001G032082E2AtanMagnitude = q11EdgeS001G032082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082E2AtanMagnitude q11EdgeS001G032082E2AtanReduced q11EdgeS001G032082E2AtanShifted q11EdgeS001G032082E2AtanPositive
    q11EdgeS001G032082E2AtanReduced_exact q11EdgeS001G032082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082E2AtanMagnitude = N3.frac (1998688005675014971529) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (1 : Int) * 637354964050000000000 < (1998688005675014971529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1361333041625014971528 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082E2AtanShifted.lo = N3.frac (4551670219644687115586897806358648110618244774424773749961977598553739381458918697916329483759960774649082328024500329923550564924578974665086905966496275868099092646040003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17e2716fefb11ada
  have hBridge24 : q11EdgeS001G032082E2AtanShifted.hi = N3.frac (4551670219658098262390862869021451835139913248687508645396852124475057487936433613768712133490379373863646327742131479148445819929963876383616530271494231175924886589862223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4b3f8ceb14ec12b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4551670219658098262390862869021451835139913248687508645396852124475057487936433613768712133490379373863646327742131479148445819929963876383616530271494231175924886589862223033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18609702758802398667582105758843946621789519565244417912490930202197559666248268038839893814209507977623030498255721615261783395529768219023487241707120712967560033142283789127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082E2AtanShifted.hi) = N3.frac (18609702758802398667582105758843946621789519565244417912490930202197559666248268038839893814209507977623030498255721615261783395529768219023487241707120712967560033142283789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4551670219644687115586897806358648110618244774424773749961977598553739381458918697916329483759960774649082328024500329923550564924578974665086905966496275868099092646040003399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18609702758815809814459795761473091201578560104453952409831604048600882699446920384530221637369450859499952948627762940866109495878416092441321961672673372040429418848737729721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082E2AtanShifted.lo) = N3.frac (18609702758815809814459795761473091201578560104453952409831604048600882699446920384530221637369450859499952948627762940866109495878416092441321961672673372040429418848737729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082E2AtanPositive.lo = N3.frac (18609702758802398667582105758843946621789519565244417912490930202197559666248268038839893814209507977623030498255721615261783395529768219023487241707120712967560033142283789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c10f1764708c4141
  have hBridge46 : q11EdgeS001G032082E2AtanPositive.hi = N3.frac (18609702758815809814459795761473091201578560104453952409831604048600882699446920384530221637369450859499952948627762940866109495878416092441321961672673372040429418848737729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce0ec33a3d49f7f0
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18609702758802398667582105758843946621789519565244417912490930202197559666248268038839893814209507977623030498255721615261783395529768219023487241707120712967560033142283789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18609702758802398667582105758843946621789519565244417912490930202197559666248268038839893814209507977623030498255721615261783395529768219023487241707120712967560033142283789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082E2AtanShifted.hi) = q11EdgeS001G032082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18609702758815809814459795761473091201578560104453952409831604048600882699446920384530221637369450859499952948627762940866109495878416092441321961672673372040429418848737729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18609702758815809814459795761473091201578560104453952409831604048600882699446920384530221637369450859499952948627762940866109495878416092441321961672673372040429418848737729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082E2AtanShifted.lo) = q11EdgeS001G032082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082E2AtanValue_exact : atanI q11EdgeS001G032082E2AtanArgument = q11EdgeS001G032082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082E2AtanArgument q11EdgeS001G032082E2AtanMagnitude q11EdgeS001G032082E2AtanPositive q11EdgeS001G032082E2AtanValue
    q11EdgeS001G032082E2AtanMagnitude_exact q11EdgeS001G032082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082E2AtanArgument = N3.frac (1998688005675014971529) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (0 : Int) * 637354964050000000000 ≤ (1998688005675014971529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1998688005675014971529 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082E2AtanPositive.lo = N3.frac (18609702758802398667582105758843946621789519565244417912490930202197559666248268038839893814209507977623030498255721615261783395529768219023487241707120712967560033142283789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c10f1764708c4141
  have hBridge10 : q11EdgeS001G032082E2AtanPositive.hi = N3.frac (18609702758815809814459795761473091201578560104453952409831604048600882699446920384530221637369450859499952948627762940866109495878416092441321961672673372040429418848737729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce0ec33a3d49f7f0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1387697608305 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18609702758802398667582105758843946621789519565244417912490930202197559666248268038839893814209507977623030498255721615261783395529768219023487241707120712967560033142283789127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14160859938419459187704532327083498804402453830675174388387460197660173430486873562416662734478390445166287543474889853464587488752755691196962421459888963272957197164899991552 rfl
  have hInt13 : (18609702758802398667582105758843946621789519565244417912490930202197559666248268038839893814209507977623030498255721615261783395529768219023487241707120712967560033142283789127 : Int) * 1099511627776 < ((1387697608305 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 584128054848711865769880662276421576757410265725810955840025769928861255417982970055027396403644830719881525177704486396431643358185061811755931066455228727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS001G032082E2AtanPositive.lo) = N3.frac (1387697608305) 1099511627776 := root129_rdn_cert (1387697608305 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1387697608307 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18609702758815809814459795761473091201578560104453952409831604048600882699446920384530221637369450859499952948627762940866109495878416092441321961672673372040429418848737729721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14161583878983242903722595920019052374770617244544433115788685477875067324075020291596442655275848667161853189975713015467712778926068476842174893589338048413317128443444330495 rfl
  have hInt17 : (18609702758815809814459795761473091201578560104453952409831604048600882699446920384530221637369450859499952948627762940866109495878416092441321961672673372040429418848737729721 : Int) * 1099511627776 ≤ (1387697608307 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 583404114284928149751817069340868006389246851856552228438800489713967361829836240875247475606186608724315878676881324393306353184872276166543458937006143586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS001G032082E2AtanPositive.hi) = N3.frac (1387697608307) 1099511627776 := root129_rup_cert (1387697608307 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082E2AtanValue.lo = N3.frac (1387697608305) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G032082E2AtanValue.hi = N3.frac (1387697608307) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1387697608305 : Int) * 1099511627776 = (1387697608305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082E2AtanPositive.lo) = q11EdgeS001G032082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1387697608307 : Int) * 1099511627776 = (1387697608307 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082E2AtanPositive.hi) = q11EdgeS001G032082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082E2 : EV := ⟨⟨((-643720803859 : Rat) / 1099511627776), ((-321860401855 : Rat) / 549755813888)⟩, ⟨((-958354741391 : Rat) / 1099511627776), ((-1916709482041 : Rat) / 2199023255552)⟩, ⟨((1387697608305 : Rat) / 1099511627776), ((1387697608307 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G032082E2AtU_exact : edge q11EdgeS001G032082E2U q11EdgeS001G032082Y = q11EdgeS001G032082E2 := by
  refine q11Edge082_exact q11EdgeS001G032082E2U q11EdgeS001G032082Y q11EdgeS001G032082E2LogArgument q11EdgeS001G032082E2AtanArgument q11EdgeS001G032082E2LogValue q11EdgeS001G032082E2AtanValue q11EdgeS001G032082E2
    q11EdgeS001G032082E2LogArgument_exact q11EdgeS001G032082E2AtanArgument_exact q11EdgeS001G032082E2LogValue_exact q11EdgeS001G032082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082E2U = N3.frac (1998688005675014971529) (5015492509685138605000) := rfl
  have hBridge5 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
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
  have hInt17 : 0 < (5015492509685138605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5015492509685138604999 rfl
  have hInt18 : (0 : Int) * 5015492509685138605000 ≤ (1998688005675014971529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1998688005675014971529 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082E2LogValue.lo = N3.frac (-958354741391) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G032082E2LogValue.hi = N3.frac (-1916709482041) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-958354741391 : Int) * (1099511627776 : Int) = (-958354741391 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E2LogValue.lo) = N3.frac (-958354741391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1916709482041 : Int) * (2199023255552 : Int) = (-1916709482041 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E2LogValue.hi) = N3.frac (-1916709482041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082E2AtanValue.lo = N3.frac (1387697608305) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G032082E2AtanValue.hi = N3.frac (1387697608307) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-958354741391 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2057866369167 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2057866369167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1998688005675014971529 : Int) * (-2057866369167 : Int) * (5514592333422242192819727892480000 : Int) = (-4113032829336075350428749108446343 : Int) * 5015492509685138605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E2LogValue.lo) - (1 : Rat))) = N3.frac (-4113032829336075350428749108446343) (5514592333422242192819727892480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (1387697608305 : Int) * (8616550520972253426280824832 : Int) = (1381962436333600400680078125 : Int) * 1003098501937027721 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082E2AtanValue.lo) = N3.frac (1381962436333600400680078125) (8616550520972253426280824832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4113032829336075350428749108446343 : Int) * 8616550520972253426280824832 + (1381962436333600400680078125 : Int) * 5514592333422242192819727892480000) * (5514592333422242192819727892480000 : Int) = (-3228576870082571093993499108446343 : Int) * 5514592333422242192819727892480000 * 8616550520972253426280824832 := rfl
  have hBridge57 : ((q11EdgeS001G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082E2AtanValue.lo)) = N3.frac (-3228576870082571093993499108446343) (5514592333422242192819727892480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1916709482041 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4115732737593 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4115732737593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1998688005675014971529 : Int) * (-4115732737593 : Int) * (11029184666844484385639455784960000 : Int) = (-8226065657191122888652312122989697 : Int) * 5015492509685138605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E2LogValue.hi) - (1 : Rat))) = N3.frac (-8226065657191122888652312122989697) (11029184666844484385639455784960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (1387697608307 : Int) * (8616550520972253426280824832 : Int) = (1381962436335592134942734375 : Int) * 1003098501937027721 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082E2AtanValue.hi) = N3.frac (1381962436335592134942734375) (8616550520972253426280824832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8226065657191122888652312122989697 : Int) * 8616550520972253426280824832 + (1381962436335592134942734375 : Int) * 11029184666844484385639455784960000) * (11029184666844484385639455784960000 : Int) = (-6457153738681564955925612122989697 : Int) * 11029184666844484385639455784960000 * 8616550520972253426280824832 := rfl
  have hBridge77 : ((q11EdgeS001G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082E2AtanValue.hi)) = N3.frac (-6457153738681564955925612122989697) (11029184666844484385639455784960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5514592333422242192819727892480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-643720803859 : Int) * 5514592333422242192819727892480000 ≤ (-3228576870082571093993499108446343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 813277748064815731026178795896832 rfl
  have hInt80 : (-3228576870082571093993499108446343 : Int) * 1099511627776 < ((-643720803859 : Int)+1) * 5514592333422242192819727892480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4701314585357426461793549096583167 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082E2AtanValue.lo))) = N3.frac (-643720803859) 1099511627776 := root129_rdn_cert (-643720803859 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11029184666844484385639455784960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-643720803710 : Int)-1) * 11029184666844484385639455784960000 < (-6457153738681564955925612122989697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517642158373062449498725839536127 rfl
  have hInt84 : (-6457153738681564955925612122989697 : Int) * 1099511627776 ≤ (-643720803710 : Int) * 11029184666844484385639455784960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10511542508471421936140729945423872 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082E2AtanValue.hi))) = N3.frac (-643720803710) 1099511627776 := root129_rup_cert (-643720803710 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082E2.g.lo = N3.frac (-643720803859) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-643720803859 : Int) * 1099511627776 = (-643720803859 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082E2AtanValue.lo))) = q11EdgeS001G032082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082E2.g.hi = N3.frac (-321860401855) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-643720803710 : Int) * 549755813888 = (-321860401855 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082E2AtanValue.hi))) = q11EdgeS001G032082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082E2.l.lo = N3.frac (-958354741391) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-958354741391 : Int) * 1099511627776 = (-958354741391 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E2LogValue.lo) = q11EdgeS001G032082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082E2.l.hi = N3.frac (-1916709482041) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1916709482041 : Int) * 2199023255552 = (-1916709482041 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E2LogValue.hi) = q11EdgeS001G032082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082E2.a.lo = N3.frac (1387697608305) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1387697608305 : Int) * 1099511627776 = (1387697608305 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G032082E2AtanValue.lo = q11EdgeS001G032082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082E2.a.hi = N3.frac (1387697608307) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1387697608307 : Int) * 1099511627776 = (1387697608307 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G032082E2AtanValue.hi = q11EdgeS001G032082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082E2_exact : edge (q11EdgeS001G032082X - 2) q11EdgeS001G032082Y = q11EdgeS001G032082E2 := by
  rw [q11EdgeS001G032082E2U_exact]
  exact q11EdgeS001G032082E2AtU_exact

end Li2Lean.P0.Q11Data
end
