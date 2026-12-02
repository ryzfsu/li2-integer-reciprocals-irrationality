/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G018.Coordinates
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
def q11EdgeS003G018082E0U : Rat := ((12019086035773117093601 : Rat) / 5085978456903348245000)
def q11EdgeS003G018082E0LogArgument : Rat := ((146712827264550585609859343964488057395147201 : Rat) / 25867176864084963361486857491744580025000000)
def q11EdgeS003G018082E0AtanArgument : Rat := ((12019086035773117093601 : Rat) / 1501465327350000000000)
theorem q11EdgeS003G018082E0U_exact : q11EdgeS003G018082X = q11EdgeS003G018082E0U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : q11EdgeS003G018082E0U = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12019086035773117093601 : Int) * 5085978456903348245000 = (12019086035773117093601 : Int) * 5085978456903348245000 := rfl
  have hBridge6 : q11EdgeS003G018082X = q11EdgeS003G018082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G018082E0LogArgument_exact : q11EdgeS003G018082E0U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082E0LogArgument := by
  have hBridge1 : q11EdgeS003G018082E0U = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hInt2 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12019086035773117093601 : Int) * (12019086035773117093601 : Int) * (25867176864084963361486857491744580025000000 : Int) = (144458429135316342951836843964488057395147201 : Int) * 5085978456903348245000 * 5085978456903348245000 := rfl
  have hBridge6 : (q11EdgeS003G018082E0U * q11EdgeS003G018082E0U) = N3.frac (144458429135316342951836843964488057395147201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E0U ^ 2) = (q11EdgeS003G018082E0U * q11EdgeS003G018082E0U) := pow_two q11EdgeS003G018082E0U
  have hBridge8 : (q11EdgeS003G018082E0U ^ 2) = N3.frac (144458429135316342951836843964488057395147201) (25867176864084963361486857491744580025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt10 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (300293065470000000 : Int) * (300293065470000000 : Int) * (1034687074563398534459474299669783201 : Int) = (90175925169369706320900000000000000 : Int) * 1017195691380669649 * 1017195691380669649 := rfl
  have hBridge14 : (q11EdgeS003G018082Y * q11EdgeS003G018082Y) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G018082Y ^ 2) = (q11EdgeS003G018082Y * q11EdgeS003G018082Y) := pow_two q11EdgeS003G018082Y
  have hBridge16 : (q11EdgeS003G018082Y ^ 2) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := hBridge15.trans hBridge14
  have hInt17 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144458429135316342951836843964488057395147201 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 25867176864084963361486857491744580025000000) * (25867176864084963361486857491744580025000000 : Int) = (146712827264550585609859343964488057395147201 : Int) * 25867176864084963361486857491744580025000000 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082E0U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (146712827264550585609859343964488057395147201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082E0LogArgument = N3.frac (146712827264550585609859343964488057395147201) (25867176864084963361486857491744580025000000) := rfl
  have hInt23 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146712827264550585609859343964488057395147201 : Int) * 25867176864084963361486857491744580025000000 = (146712827264550585609859343964488057395147201 : Int) * 25867176864084963361486857491744580025000000 := rfl
  have hBridge26 : ((q11EdgeS003G018082E0U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082E0AtanArgument_exact : q11EdgeS003G018082E0U / q11EdgeS003G018082Y = q11EdgeS003G018082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G018082E0U = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12019086035773117093601 : Int) * 1017195691380669649 * (1501465327350000000000 : Int) = (12019086035773117093601 : Int) * 5085978456903348245000 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082E0U / q11EdgeS003G018082Y) = N3.frac (12019086035773117093601) (1501465327350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082E0AtanArgument = N3.frac (12019086035773117093601) (1501465327350000000000) := rfl
  have hInt10 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12019086035773117093601 : Int) * 1501465327350000000000 = (12019086035773117093601 : Int) * 1501465327350000000000 := rfl
  have hBridge13 : (q11EdgeS003G018082E0U / q11EdgeS003G018082Y) = q11EdgeS003G018082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082E0LogK : Int := 3
def q11EdgeS003G018082E0LogDown : Rat := ((779522927689 : Rat) / 1099511627776)
def q11EdgeS003G018082E0LogUp : Rat := ((389761463845 : Rat) / 549755813888)
def q11EdgeS003G018082E0LogY : Rat := ((-319988700087 : Rat) / 1879034555465)
theorem q11EdgeS003G018082E0LogK_exact : logRed q11EdgeS003G018082E0LogArgument = q11EdgeS003G018082E0LogK := by
  have hBridge1 : q11EdgeS003G018082E0LogArgument = N3.frac (146712827264550585609859343964488057395147201) (25867176864084963361486857491744580025000000) := rfl
  have hInt2 : (25867176864084963361486857491744580025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7962059592858581901406022711065946650307199 : Int) * 146712827264550585609859343964488057395147201 + (45159016766882157583244075495759472308717539 : Int) * 25867176864084963361486857491744580025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082E0LogArgument.num = (146712827264550585609859343964488057395147201 : Int) ∧ q11EdgeS003G018082E0LogArgument.den = (25867176864084963361486857491744580025000000 : Nat) := N3.canonical hInt2 (-7962059592858581901406022711065946650307199) (45159016766882157583244075495759472308717539) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 146712827264550585609859343964488057395147201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (146712827264550585609859343964488057395147201 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 146712827264550585609859343964488057395147201 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25867176864084963361486857491744580025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25867176864084963361486857491744580025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25867176864084963361486857491744580025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (103468707456339853445947429966978320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146712827264550585609859343964488057395147201 : Int) * 1 * (103468707456339853445947429966978320100000000 : Int) = (146712827264550585609859343964488057395147201 : Int) * 25867176864084963361486857491744580025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G018082E0LogArgument / pow2z (2 : Int)) = N3.frac (146712827264550585609859343964488057395147201) (103468707456339853445947429966978320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (103468707456339853445947429966978320100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103468707456339853445947429966978320099999999 rfl
  have hInt41 : (4 : Int) * 103468707456339853445947429966978320100000000 < (146712827264550585609859343964488057395147201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26263651968292343045788312025550891785441602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G018082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G018082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 146712827264550585609859343964488057395147201 : Int) - (Nat.log2 25867176864084963361486857491744580025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G018082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G018082E0LogDown_exact : rdn (q11EdgeS003G018082E0LogArgument / pow2z q11EdgeS003G018082E0LogK) = q11EdgeS003G018082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G018082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G018082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E0LogArgument = N3.frac (146712827264550585609859343964488057395147201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (206937414912679706891894859933956640200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146712827264550585609859343964488057395147201 : Int) * 1 * (206937414912679706891894859933956640200000000 : Int) = (146712827264550585609859343964488057395147201 : Int) * 25867176864084963361486857491744580025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082E0LogArgument / pow2z q11EdgeS003G018082E0LogK) = N3.frac (146712827264550585609859343964488057395147201) (206937414912679706891894859933956640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (206937414912679706891894859933956640200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (779522927689 : Int) * 206937414912679706891894859933956640200000000 ≤ (146712827264550585609859343964488057395147201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139714360282217116309279770764422916840254976 rfl
  have hInt18 : (146712827264550585609859343964488057395147201 : Int) * 1099511627776 < ((779522927689 : Int)+1) * 206937414912679706891894859933956640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67223054630462590582615089169533723359745023 rfl
  have hBridge19 : (rdn (q11EdgeS003G018082E0LogArgument / pow2z q11EdgeS003G018082E0LogK)) = N3.frac (779522927689) 1099511627776 := root129_rdn_cert (779522927689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082E0LogDown = N3.frac (779522927689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (779522927689 : Int) * 1099511627776 = (779522927689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G018082E0LogArgument / pow2z q11EdgeS003G018082E0LogK)) = q11EdgeS003G018082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082E0LogUp_exact : rup (q11EdgeS003G018082E0LogArgument / pow2z q11EdgeS003G018082E0LogK) = q11EdgeS003G018082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G018082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G018082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E0LogArgument = N3.frac (146712827264550585609859343964488057395147201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (206937414912679706891894859933956640200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146712827264550585609859343964488057395147201 : Int) * 1 * (206937414912679706891894859933956640200000000 : Int) = (146712827264550585609859343964488057395147201 : Int) * 25867176864084963361486857491744580025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082E0LogArgument / pow2z q11EdgeS003G018082E0LogK) = N3.frac (146712827264550585609859343964488057395147201) (206937414912679706891894859933956640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (206937414912679706891894859933956640200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((779522927690 : Int)-1) * 206937414912679706891894859933956640200000000 < (146712827264550585609859343964488057395147201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139714360282217116309279770764422916840254975 rfl
  have hInt18 : (146712827264550585609859343964488057395147201 : Int) * 1099511627776 ≤ (779522927690 : Int) * 206937414912679706891894859933956640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67223054630462590582615089169533723359745024 rfl
  have hBridge19 : (rup (q11EdgeS003G018082E0LogArgument / pow2z q11EdgeS003G018082E0LogK)) = N3.frac (779522927690) 1099511627776 := root129_rup_cert (779522927690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082E0LogUp = N3.frac (389761463845) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (779522927690 : Int) * 549755813888 = (389761463845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G018082E0LogArgument / pow2z q11EdgeS003G018082E0LogK)) = q11EdgeS003G018082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082E0LogY_exact : logCoordinate q11EdgeS003G018082E0LogDown = q11EdgeS003G018082E0LogY := by
  have hBridge1 : q11EdgeS003G018082E0LogDown = N3.frac (779522927689) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((779522927689 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-319988700087 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082E0LogDown - (1 : Rat)) = N3.frac (-319988700087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((779522927689 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1879034555465 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082E0LogDown + (1 : Rat)) = N3.frac (1879034555465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-319988700087 : Int) * 1099511627776 * (1879034555465 : Int) = (-319988700087 : Int) * 1099511627776 * (1879034555465 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082E0LogDown - (1 : Rat)) / (q11EdgeS003G018082E0LogDown + (1 : Rat))) = N3.frac (-319988700087) (1879034555465) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082E0LogDown = ((q11EdgeS003G018082E0LogDown - (1 : Rat)) / (q11EdgeS003G018082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082E0LogDown = N3.frac (-319988700087) (1879034555465) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082E0LogY = N3.frac (-319988700087) (1879034555465) := rfl
  have hInt23 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-319988700087 : Int) * 1879034555465 = (-319988700087 : Int) * 1879034555465 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082E0LogDown = q11EdgeS003G018082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082E0LogH0 : Rat := ((6095260420646269997953668311552253122316735063260319423287284581804536378043912855820437048690745622674616051220478800541124 : Rat) / 6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875)
def q11EdgeS003G018082E0LogH1 : Rat := ((1739882675348533206350292288513633170077443027659936589715598372033472863454847297003712804311621163 : Rat) / 5128520250463569209681919179020113072977935287983875197676638082433120885987882818838974605950390625)
def q11EdgeS003G018082E0LogH2 : Rat := ((98886948537915036110219581558894259525471904681270282693437918534020746784 : Rat) / 484173801595480208355137757856386491438795379774547848357313493911499046875)
def q11EdgeS003G018082E0LogH3 : Rat := ((140296212189586675637972853090975179292131387717527 : Rat) / 959908401011934020813257294490110272415009947798125)
def q11EdgeS003G018082E0LogH4 : Rat := ((39760014380597364079296596 : Rat) / 349546315202523465975256275)
def q11EdgeS003G018082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082E0LogP1 : Rat := ((102392768183368033807569 : Rat) / 3530770860631550161366225)
def q11EdgeS003G018082E0LogP2 : Rat := ((10484278976252945122172974344437767735721689761 : Rat) / 12466342870284857413159185642728704836558570750625)
def q11EdgeS003G018082E0LogP3 : Rat := ((1073514346785226940976923964003386072868760971239462187479839391601009 : Rat) / 44015800145043655305012523441489681039890489070413440759755772173772640625)
def q11EdgeS003G018082E0LogP4 : Rat := ((109920105651899503029023713944383642541339354783366778131297881580399878777612158781132237121 : Rat) / 155409704559502097263088459970306456756907129938905309020504184316155178363269176328453775937890625)
def q11EdgeS003G018082E0LogP5 : Rat := ((11255023896706268222275186793714089311712242540135437267687446154085592066083121422946771629988910216487532592568849 : Rat) / 548716056318048165117829390724079334608801467351310163289653198229079497705208924814196675931134013792708234311994619140625)
def q11EdgeS003G018082E0LogP6 : Rat := ((1152433052753712488625427609453622714290910978459709684702577251833154679462262854582434152899027188268609396312777934825392466452249818081 : Rat) / 1937390662408425067386402402831130539917546999416134700404813746380287826647481856124865003738644286914184003157083409945517491247805629785400390625)
theorem q11EdgeS003G018082E0LogH6_exact : hsum (q11EdgeS003G018082E0LogY ^ 2) 6 0 = q11EdgeS003G018082E0LogH6 := by
  have hBridge1 : q11EdgeS003G018082E0LogY = N3.frac (-319988700087) (1879034555465) := rfl
  have hInt2 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319988700087 : Int) * (-319988700087 : Int) * (3530770860631550161366225 : Int) = (102392768183368033807569 : Int) * 1879034555465 * 1879034555465 := rfl
  have hBridge6 : (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) = N3.frac (102392768183368033807569) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E0LogY ^ 2) = (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) := pow_two q11EdgeS003G018082E0LogY
  have hBridge8 : (q11EdgeS003G018082E0LogY ^ 2) = N3.frac (102392768183368033807569) (3530770860631550161366225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082E0LogH5_exact : hsum (q11EdgeS003G018082E0LogY ^ 2) 5 1 = q11EdgeS003G018082E0LogH5 := by
  have hBridge1 : q11EdgeS003G018082E0LogY = N3.frac (-319988700087) (1879034555465) := rfl
  have hInt2 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319988700087 : Int) * (-319988700087 : Int) * (3530770860631550161366225 : Int) = (102392768183368033807569 : Int) * 1879034555465 * 1879034555465 := rfl
  have hBridge6 : (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) = N3.frac (102392768183368033807569) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E0LogY ^ 2) = (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) := pow_two q11EdgeS003G018082E0LogY
  have hBridge8 : (q11EdgeS003G018082E0LogY ^ 2) = N3.frac (102392768183368033807569) (3530770860631550161366225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102392768183368033807569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3530770860631550161366225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH6)) = q11EdgeS003G018082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082E0LogY ^ 2) 5 0 q11EdgeS003G018082E0LogH6 q11EdgeS003G018082E0LogH5 q11EdgeS003G018082E0LogH6_exact hBridge32
theorem q11EdgeS003G018082E0LogH4_exact : hsum (q11EdgeS003G018082E0LogY ^ 2) 4 2 = q11EdgeS003G018082E0LogH4 := by
  have hBridge1 : q11EdgeS003G018082E0LogY = N3.frac (-319988700087) (1879034555465) := rfl
  have hInt2 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319988700087 : Int) * (-319988700087 : Int) * (3530770860631550161366225 : Int) = (102392768183368033807569 : Int) * 1879034555465 * 1879034555465 := rfl
  have hBridge6 : (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) = N3.frac (102392768183368033807569) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E0LogY ^ 2) = (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) := pow_two q11EdgeS003G018082E0LogY
  have hBridge8 : (q11EdgeS003G018082E0LogY ^ 2) = N3.frac (102392768183368033807569) (3530770860631550161366225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E0LogH4 = N3.frac (39760014380597364079296596) (349546315202523465975256275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38838479466947051775028475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102392768183368033807569 : Int) * (1 : Int) * (38838479466947051775028475 : Int) = (102392768183368033807569 : Int) * 3530770860631550161366225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH5) = N3.frac (102392768183368033807569) (38838479466947051775028475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38838479466947051775028475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (349546315202523465975256275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38838479466947051775028475 + (102392768183368033807569 : Int) * 9) * (349546315202523465975256275 : Int) = (39760014380597364079296596 : Int) * 9 * 38838479466947051775028475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH5)) = N3.frac (39760014380597364079296596) (349546315202523465975256275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (349546315202523465975256275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (349546315202523465975256275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39760014380597364079296596 : Int) * 349546315202523465975256275 = (39760014380597364079296596 : Int) * 349546315202523465975256275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH5)) = q11EdgeS003G018082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082E0LogY ^ 2) 4 1 q11EdgeS003G018082E0LogH5 q11EdgeS003G018082E0LogH4 q11EdgeS003G018082E0LogH5_exact hBridge32
theorem q11EdgeS003G018082E0LogH3_exact : hsum (q11EdgeS003G018082E0LogY ^ 2) 3 3 = q11EdgeS003G018082E0LogH3 := by
  have hBridge1 : q11EdgeS003G018082E0LogY = N3.frac (-319988700087) (1879034555465) := rfl
  have hInt2 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319988700087 : Int) * (-319988700087 : Int) * (3530770860631550161366225 : Int) = (102392768183368033807569 : Int) * 1879034555465 * 1879034555465 := rfl
  have hBridge6 : (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) = N3.frac (102392768183368033807569) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E0LogY ^ 2) = (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) := pow_two q11EdgeS003G018082E0LogY
  have hBridge8 : (q11EdgeS003G018082E0LogY ^ 2) = N3.frac (102392768183368033807569) (3530770860631550161366225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E0LogH3 = N3.frac (140296212189586675637972853090975179292131387717527) (959908401011934020813257294490110272415009947798125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082E0LogH4 = N3.frac (39760014380597364079296596) (349546315202523465975256275) := rfl
  have hInt19 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (349546315202523465975256275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137129771573133431544751042070015753202144278256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102392768183368033807569 : Int) * (39760014380597364079296596 : Int) * (137129771573133431544751042070015753202144278256875 : Int) = (452348659493320584745973002994203727141015637236 : Int) * 3530770860631550161366225 * 349546315202523465975256275 := rfl
  have hBridge23 : ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH4) = N3.frac (452348659493320584745973002994203727141015637236) (137129771573133431544751042070015753202144278256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137129771573133431544751042070015753202144278256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (959908401011934020813257294490110272415009947798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 137129771573133431544751042070015753202144278256875 + (452348659493320584745973002994203727141015637236 : Int) * 7) * (959908401011934020813257294490110272415009947798125 : Int) = (140296212189586675637972853090975179292131387717527 : Int) * 7 * 137129771573133431544751042070015753202144278256875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH4)) = N3.frac (140296212189586675637972853090975179292131387717527) (959908401011934020813257294490110272415009947798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (959908401011934020813257294490110272415009947798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (959908401011934020813257294490110272415009947798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140296212189586675637972853090975179292131387717527 : Int) * 959908401011934020813257294490110272415009947798125 = (140296212189586675637972853090975179292131387717527 : Int) * 959908401011934020813257294490110272415009947798125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH4)) = q11EdgeS003G018082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082E0LogY ^ 2) 3 2 q11EdgeS003G018082E0LogH4 q11EdgeS003G018082E0LogH3 q11EdgeS003G018082E0LogH4_exact hBridge32
theorem q11EdgeS003G018082E0LogH2_exact : hsum (q11EdgeS003G018082E0LogY ^ 2) 2 4 = q11EdgeS003G018082E0LogH2 := by
  have hBridge1 : q11EdgeS003G018082E0LogY = N3.frac (-319988700087) (1879034555465) := rfl
  have hInt2 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319988700087 : Int) * (-319988700087 : Int) * (3530770860631550161366225 : Int) = (102392768183368033807569 : Int) * 1879034555465 * 1879034555465 := rfl
  have hBridge6 : (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) = N3.frac (102392768183368033807569) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E0LogY ^ 2) = (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) := pow_two q11EdgeS003G018082E0LogY
  have hBridge8 : (q11EdgeS003G018082E0LogY ^ 2) = N3.frac (102392768183368033807569) (3530770860631550161366225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E0LogH2 = N3.frac (98886948537915036110219581558894259525471904681270282693437918534020746784) (484173801595480208355137757856386491438795379774547848357313493911499046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082E0LogH3 = N3.frac (140296212189586675637972853090975179292131387717527) (959908401011934020813257294490110272415009947798125) := rfl
  have hInt19 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (959908401011934020813257294490110272415009947798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (484173801595480208355137757856386491438795379774547848357313493911499046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102392768183368033807569 : Int) * (140296212189586675637972853090975179292131387717527 : Int) * (484173801595480208355137757856386491438795379774547848357313493911499046875 : Int) = (2052188218818994439192029987616961237712828726360713021975219751720937409 : Int) * 3530770860631550161366225 * 959908401011934020813257294490110272415009947798125 := rfl
  have hBridge23 : ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH3) = N3.frac (2052188218818994439192029987616961237712828726360713021975219751720937409) (484173801595480208355137757856386491438795379774547848357313493911499046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (484173801595480208355137757856386491438795379774547848357313493911499046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (484173801595480208355137757856386491438795379774547848357313493911499046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 484173801595480208355137757856386491438795379774547848357313493911499046875 + (2052188218818994439192029987616961237712828726360713021975219751720937409 : Int) * 5) * (484173801595480208355137757856386491438795379774547848357313493911499046875 : Int) = (98886948537915036110219581558894259525471904681270282693437918534020746784 : Int) * 5 * 484173801595480208355137757856386491438795379774547848357313493911499046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH3)) = N3.frac (98886948537915036110219581558894259525471904681270282693437918534020746784) (484173801595480208355137757856386491438795379774547848357313493911499046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (484173801595480208355137757856386491438795379774547848357313493911499046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (484173801595480208355137757856386491438795379774547848357313493911499046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98886948537915036110219581558894259525471904681270282693437918534020746784 : Int) * 484173801595480208355137757856386491438795379774547848357313493911499046875 = (98886948537915036110219581558894259525471904681270282693437918534020746784 : Int) * 484173801595480208355137757856386491438795379774547848357313493911499046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH3)) = q11EdgeS003G018082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082E0LogY ^ 2) 2 3 q11EdgeS003G018082E0LogH3 q11EdgeS003G018082E0LogH2 q11EdgeS003G018082E0LogH3_exact hBridge32
theorem q11EdgeS003G018082E0LogH1_exact : hsum (q11EdgeS003G018082E0LogY ^ 2) 1 5 = q11EdgeS003G018082E0LogH1 := by
  have hBridge1 : q11EdgeS003G018082E0LogY = N3.frac (-319988700087) (1879034555465) := rfl
  have hInt2 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319988700087 : Int) * (-319988700087 : Int) * (3530770860631550161366225 : Int) = (102392768183368033807569 : Int) * 1879034555465 * 1879034555465 := rfl
  have hBridge6 : (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) = N3.frac (102392768183368033807569) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E0LogY ^ 2) = (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) := pow_two q11EdgeS003G018082E0LogY
  have hBridge8 : (q11EdgeS003G018082E0LogY ^ 2) = N3.frac (102392768183368033807569) (3530770860631550161366225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E0LogH1 = N3.frac (1739882675348533206350292288513633170077443027659936589715598372033472863454847297003712804311621163) (5128520250463569209681919179020113072977935287983875197676638082433120885987882818838974605950390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082E0LogH2 = N3.frac (98886948537915036110219581558894259525471904681270282693437918534020746784) (484173801595480208355137757856386491438795379774547848357313493911499046875) := rfl
  have hInt19 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (484173801595480208355137757856386491438795379774547848357313493911499046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1709506750154523069893973059673371024325978429327958399225546027477706961995960939612991535316796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102392768183368033807569 : Int) * (98886948537915036110219581558894259525471904681270282693437918534020746784 : Int) * (1709506750154523069893973059673371024325978429327958399225546027477706961995960939612991535316796875 : Int) = (10125308398003378818773076280087381917154866110659396830017448185255300486295452463573756331608096 : Int) * 3530770860631550161366225 * 484173801595480208355137757856386491438795379774547848357313493911499046875 := rfl
  have hBridge23 : ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH2) = N3.frac (10125308398003378818773076280087381917154866110659396830017448185255300486295452463573756331608096) (1709506750154523069893973059673371024325978429327958399225546027477706961995960939612991535316796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1709506750154523069893973059673371024325978429327958399225546027477706961995960939612991535316796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5128520250463569209681919179020113072977935287983875197676638082433120885987882818838974605950390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1709506750154523069893973059673371024325978429327958399225546027477706961995960939612991535316796875 + (10125308398003378818773076280087381917154866110659396830017448185255300486295452463573756331608096 : Int) * 3) * (5128520250463569209681919179020113072977935287983875197676638082433120885987882818838974605950390625 : Int) = (1739882675348533206350292288513633170077443027659936589715598372033472863454847297003712804311621163 : Int) * 3 * 1709506750154523069893973059673371024325978429327958399225546027477706961995960939612991535316796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH2)) = N3.frac (1739882675348533206350292288513633170077443027659936589715598372033472863454847297003712804311621163) (5128520250463569209681919179020113072977935287983875197676638082433120885987882818838974605950390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5128520250463569209681919179020113072977935287983875197676638082433120885987882818838974605950390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5128520250463569209681919179020113072977935287983875197676638082433120885987882818838974605950390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1739882675348533206350292288513633170077443027659936589715598372033472863454847297003712804311621163 : Int) * 5128520250463569209681919179020113072977935287983875197676638082433120885987882818838974605950390625 = (1739882675348533206350292288513633170077443027659936589715598372033472863454847297003712804311621163 : Int) * 5128520250463569209681919179020113072977935287983875197676638082433120885987882818838974605950390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH2)) = q11EdgeS003G018082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082E0LogY ^ 2) 1 4 q11EdgeS003G018082E0LogH2 q11EdgeS003G018082E0LogH1 q11EdgeS003G018082E0LogH2_exact hBridge32
theorem q11EdgeS003G018082E0LogH0_exact : hsum (q11EdgeS003G018082E0LogY ^ 2) 0 6 = q11EdgeS003G018082E0LogH0 := by
  have hBridge1 : q11EdgeS003G018082E0LogY = N3.frac (-319988700087) (1879034555465) := rfl
  have hInt2 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319988700087 : Int) * (-319988700087 : Int) * (3530770860631550161366225 : Int) = (102392768183368033807569 : Int) * 1879034555465 * 1879034555465 := rfl
  have hBridge6 : (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) = N3.frac (102392768183368033807569) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E0LogY ^ 2) = (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) := pow_two q11EdgeS003G018082E0LogY
  have hBridge8 : (q11EdgeS003G018082E0LogY ^ 2) = N3.frac (102392768183368033807569) (3530770860631550161366225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E0LogH0 = N3.frac (6095260420646269997953668311552253122316735063260319423287284581804536378043912855820437048690745622674616051220478800541124) (6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082E0LogH1 = N3.frac (1739882675348533206350292288513633170077443027659936589715598372033472863454847297003712804311621163) (5128520250463569209681919179020113072977935287983875197676638082433120885987882818838974605950390625) := rfl
  have hInt19 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5128520250463569209681919179020113072977935287983875197676638082433120885987882818838974605950390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102392768183368033807569 : Int) * (1739882675348533206350292288513633170077443027659936589715598372033472863454847297003712804311621163 : Int) * (6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875 : Int) = (59383801147740181657545013587380441619918922395907627101099401284661903286614682864273613448271470954825473788537989994249 : Int) * 3530770860631550161366225 * 5128520250463569209681919179020113072977935287983875197676638082433120885987882818838974605950390625 := rfl
  have hBridge23 : ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH1) = N3.frac (59383801147740181657545013587380441619918922395907627101099401284661903286614682864273613448271470954825473788537989994249) (6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875 + (59383801147740181657545013587380441619918922395907627101099401284661903286614682864273613448271470954825473788537989994249 : Int) * 1) * (6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875 : Int) = (6095260420646269997953668311552253122316735063260319423287284581804536378043912855820437048690745622674616051220478800541124 : Int) * 1 * 6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH1)) = N3.frac (6095260420646269997953668311552253122316735063260319423287284581804536378043912855820437048690745622674616051220478800541124) (6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6095260420646269997953668311552253122316735063260319423287284581804536378043912855820437048690745622674616051220478800541124 : Int) * 6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875 = (6095260420646269997953668311552253122316735063260319423287284581804536378043912855820437048690745622674616051220478800541124 : Int) * 6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082E0LogY ^ 2) * q11EdgeS003G018082E0LogH1)) = q11EdgeS003G018082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082E0LogY ^ 2) 0 5 q11EdgeS003G018082E0LogH1 q11EdgeS003G018082E0LogH0 q11EdgeS003G018082E0LogH1_exact hBridge32
theorem q11EdgeS003G018082E0LogP0_exact : (q11EdgeS003G018082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082E0LogP0 := by
  have hBridge1 : q11EdgeS003G018082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082E0LogP1_exact : (q11EdgeS003G018082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082E0LogP1 := by
  have hBridge1 : q11EdgeS003G018082E0LogP1 = N3.frac (102392768183368033807569) (3530770860631550161366225) := rfl
  have hBridge2 : q11EdgeS003G018082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082E0LogY = N3.frac (-319988700087) (1879034555465) := rfl
  have hInt4 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319988700087 : Int) * (-319988700087 : Int) * (3530770860631550161366225 : Int) = (102392768183368033807569 : Int) * 1879034555465 * 1879034555465 := rfl
  have hBridge8 : (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) = N3.frac (102392768183368033807569) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E0LogY ^ 2) = (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) := pow_two q11EdgeS003G018082E0LogY
  have hBridge10 : (q11EdgeS003G018082E0LogY ^ 2) = N3.frac (102392768183368033807569) (3530770860631550161366225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (102392768183368033807569 : Int) * (3530770860631550161366225 : Int) = (102392768183368033807569 : Int) * 1 * 3530770860631550161366225 := rfl
  have hBridge15 : (q11EdgeS003G018082E0LogP0 * (q11EdgeS003G018082E0LogY ^ 2)) = N3.frac (102392768183368033807569) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102392768183368033807569 : Int) * 3530770860631550161366225 = (102392768183368033807569 : Int) * 3530770860631550161366225 := rfl
  have hBridge19 : (q11EdgeS003G018082E0LogP0 * (q11EdgeS003G018082E0LogY ^ 2)) = q11EdgeS003G018082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E0LogY ^ 2) 0 q11EdgeS003G018082E0LogP0 q11EdgeS003G018082E0LogP1 q11EdgeS003G018082E0LogP0_exact hBridge19
theorem q11EdgeS003G018082E0LogP2_exact : (q11EdgeS003G018082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082E0LogP2 := by
  have hBridge1 : q11EdgeS003G018082E0LogP2 = N3.frac (10484278976252945122172974344437767735721689761) (12466342870284857413159185642728704836558570750625) := rfl
  have hBridge2 : q11EdgeS003G018082E0LogP1 = N3.frac (102392768183368033807569) (3530770860631550161366225) := rfl
  have hBridge3 : q11EdgeS003G018082E0LogY = N3.frac (-319988700087) (1879034555465) := rfl
  have hInt4 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319988700087 : Int) * (-319988700087 : Int) * (3530770860631550161366225 : Int) = (102392768183368033807569 : Int) * 1879034555465 * 1879034555465 := rfl
  have hBridge8 : (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) = N3.frac (102392768183368033807569) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E0LogY ^ 2) = (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) := pow_two q11EdgeS003G018082E0LogY
  have hBridge10 : (q11EdgeS003G018082E0LogY ^ 2) = N3.frac (102392768183368033807569) (3530770860631550161366225) := hBridge9.trans hBridge8
  have hInt11 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12466342870284857413159185642728704836558570750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102392768183368033807569 : Int) * (102392768183368033807569 : Int) * (12466342870284857413159185642728704836558570750625 : Int) = (10484278976252945122172974344437767735721689761 : Int) * 3530770860631550161366225 * 3530770860631550161366225 := rfl
  have hBridge15 : (q11EdgeS003G018082E0LogP1 * (q11EdgeS003G018082E0LogY ^ 2)) = N3.frac (10484278976252945122172974344437767735721689761) (12466342870284857413159185642728704836558570750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12466342870284857413159185642728704836558570750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12466342870284857413159185642728704836558570750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10484278976252945122172974344437767735721689761 : Int) * 12466342870284857413159185642728704836558570750625 = (10484278976252945122172974344437767735721689761 : Int) * 12466342870284857413159185642728704836558570750625 := rfl
  have hBridge19 : (q11EdgeS003G018082E0LogP1 * (q11EdgeS003G018082E0LogY ^ 2)) = q11EdgeS003G018082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E0LogY ^ 2) 1 q11EdgeS003G018082E0LogP1 q11EdgeS003G018082E0LogP2 q11EdgeS003G018082E0LogP1_exact hBridge19
theorem q11EdgeS003G018082E0LogP3_exact : (q11EdgeS003G018082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082E0LogP3 := by
  have hBridge1 : q11EdgeS003G018082E0LogP3 = N3.frac (1073514346785226940976923964003386072868760971239462187479839391601009) (44015800145043655305012523441489681039890489070413440759755772173772640625) := rfl
  have hBridge2 : q11EdgeS003G018082E0LogP2 = N3.frac (10484278976252945122172974344437767735721689761) (12466342870284857413159185642728704836558570750625) := rfl
  have hBridge3 : q11EdgeS003G018082E0LogY = N3.frac (-319988700087) (1879034555465) := rfl
  have hInt4 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319988700087 : Int) * (-319988700087 : Int) * (3530770860631550161366225 : Int) = (102392768183368033807569 : Int) * 1879034555465 * 1879034555465 := rfl
  have hBridge8 : (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) = N3.frac (102392768183368033807569) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E0LogY ^ 2) = (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) := pow_two q11EdgeS003G018082E0LogY
  have hBridge10 : (q11EdgeS003G018082E0LogY ^ 2) = N3.frac (102392768183368033807569) (3530770860631550161366225) := hBridge9.trans hBridge8
  have hInt11 : (12466342870284857413159185642728704836558570750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44015800145043655305012523441489681039890489070413440759755772173772640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10484278976252945122172974344437767735721689761 : Int) * (102392768183368033807569 : Int) * (44015800145043655305012523441489681039890489070413440759755772173772640625 : Int) = (1073514346785226940976923964003386072868760971239462187479839391601009 : Int) * 12466342870284857413159185642728704836558570750625 * 3530770860631550161366225 := rfl
  have hBridge15 : (q11EdgeS003G018082E0LogP2 * (q11EdgeS003G018082E0LogY ^ 2)) = N3.frac (1073514346785226940976923964003386072868760971239462187479839391601009) (44015800145043655305012523441489681039890489070413440759755772173772640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44015800145043655305012523441489681039890489070413440759755772173772640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44015800145043655305012523441489681039890489070413440759755772173772640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1073514346785226940976923964003386072868760971239462187479839391601009 : Int) * 44015800145043655305012523441489681039890489070413440759755772173772640625 = (1073514346785226940976923964003386072868760971239462187479839391601009 : Int) * 44015800145043655305012523441489681039890489070413440759755772173772640625 := rfl
  have hBridge19 : (q11EdgeS003G018082E0LogP2 * (q11EdgeS003G018082E0LogY ^ 2)) = q11EdgeS003G018082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E0LogY ^ 2) 2 q11EdgeS003G018082E0LogP2 q11EdgeS003G018082E0LogP3 q11EdgeS003G018082E0LogP2_exact hBridge19
theorem q11EdgeS003G018082E0LogP4_exact : (q11EdgeS003G018082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082E0LogP4 := by
  have hBridge1 : q11EdgeS003G018082E0LogP4 = N3.frac (109920105651899503029023713944383642541339354783366778131297881580399878777612158781132237121) (155409704559502097263088459970306456756907129938905309020504184316155178363269176328453775937890625) := rfl
  have hBridge2 : q11EdgeS003G018082E0LogP3 = N3.frac (1073514346785226940976923964003386072868760971239462187479839391601009) (44015800145043655305012523441489681039890489070413440759755772173772640625) := rfl
  have hBridge3 : q11EdgeS003G018082E0LogY = N3.frac (-319988700087) (1879034555465) := rfl
  have hInt4 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319988700087 : Int) * (-319988700087 : Int) * (3530770860631550161366225 : Int) = (102392768183368033807569 : Int) * 1879034555465 * 1879034555465 := rfl
  have hBridge8 : (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) = N3.frac (102392768183368033807569) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E0LogY ^ 2) = (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) := pow_two q11EdgeS003G018082E0LogY
  have hBridge10 : (q11EdgeS003G018082E0LogY ^ 2) = N3.frac (102392768183368033807569) (3530770860631550161366225) := hBridge9.trans hBridge8
  have hInt11 : (44015800145043655305012523441489681039890489070413440759755772173772640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155409704559502097263088459970306456756907129938905309020504184316155178363269176328453775937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1073514346785226940976923964003386072868760971239462187479839391601009 : Int) * (102392768183368033807569 : Int) * (155409704559502097263088459970306456756907129938905309020504184316155178363269176328453775937890625 : Int) = (109920105651899503029023713944383642541339354783366778131297881580399878777612158781132237121 : Int) * 44015800145043655305012523441489681039890489070413440759755772173772640625 * 3530770860631550161366225 := rfl
  have hBridge15 : (q11EdgeS003G018082E0LogP3 * (q11EdgeS003G018082E0LogY ^ 2)) = N3.frac (109920105651899503029023713944383642541339354783366778131297881580399878777612158781132237121) (155409704559502097263088459970306456756907129938905309020504184316155178363269176328453775937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (155409704559502097263088459970306456756907129938905309020504184316155178363269176328453775937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (155409704559502097263088459970306456756907129938905309020504184316155178363269176328453775937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109920105651899503029023713944383642541339354783366778131297881580399878777612158781132237121 : Int) * 155409704559502097263088459970306456756907129938905309020504184316155178363269176328453775937890625 = (109920105651899503029023713944383642541339354783366778131297881580399878777612158781132237121 : Int) * 155409704559502097263088459970306456756907129938905309020504184316155178363269176328453775937890625 := rfl
  have hBridge19 : (q11EdgeS003G018082E0LogP3 * (q11EdgeS003G018082E0LogY ^ 2)) = q11EdgeS003G018082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E0LogY ^ 2) 3 q11EdgeS003G018082E0LogP3 q11EdgeS003G018082E0LogP4 q11EdgeS003G018082E0LogP3_exact hBridge19
theorem q11EdgeS003G018082E0LogP5_exact : (q11EdgeS003G018082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082E0LogP5 := by
  have hBridge1 : q11EdgeS003G018082E0LogP5 = N3.frac (11255023896706268222275186793714089311712242540135437267687446154085592066083121422946771629988910216487532592568849) (548716056318048165117829390724079334608801467351310163289653198229079497705208924814196675931134013792708234311994619140625) := rfl
  have hBridge2 : q11EdgeS003G018082E0LogP4 = N3.frac (109920105651899503029023713944383642541339354783366778131297881580399878777612158781132237121) (155409704559502097263088459970306456756907129938905309020504184316155178363269176328453775937890625) := rfl
  have hBridge3 : q11EdgeS003G018082E0LogY = N3.frac (-319988700087) (1879034555465) := rfl
  have hInt4 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319988700087 : Int) * (-319988700087 : Int) * (3530770860631550161366225 : Int) = (102392768183368033807569 : Int) * 1879034555465 * 1879034555465 := rfl
  have hBridge8 : (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) = N3.frac (102392768183368033807569) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E0LogY ^ 2) = (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) := pow_two q11EdgeS003G018082E0LogY
  have hBridge10 : (q11EdgeS003G018082E0LogY ^ 2) = N3.frac (102392768183368033807569) (3530770860631550161366225) := hBridge9.trans hBridge8
  have hInt11 : (155409704559502097263088459970306456756907129938905309020504184316155178363269176328453775937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (548716056318048165117829390724079334608801467351310163289653198229079497705208924814196675931134013792708234311994619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109920105651899503029023713944383642541339354783366778131297881580399878777612158781132237121 : Int) * (102392768183368033807569 : Int) * (548716056318048165117829390724079334608801467351310163289653198229079497705208924814196675931134013792708234311994619140625 : Int) = (11255023896706268222275186793714089311712242540135437267687446154085592066083121422946771629988910216487532592568849 : Int) * 155409704559502097263088459970306456756907129938905309020504184316155178363269176328453775937890625 * 3530770860631550161366225 := rfl
  have hBridge15 : (q11EdgeS003G018082E0LogP4 * (q11EdgeS003G018082E0LogY ^ 2)) = N3.frac (11255023896706268222275186793714089311712242540135437267687446154085592066083121422946771629988910216487532592568849) (548716056318048165117829390724079334608801467351310163289653198229079497705208924814196675931134013792708234311994619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (548716056318048165117829390724079334608801467351310163289653198229079497705208924814196675931134013792708234311994619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (548716056318048165117829390724079334608801467351310163289653198229079497705208924814196675931134013792708234311994619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11255023896706268222275186793714089311712242540135437267687446154085592066083121422946771629988910216487532592568849 : Int) * 548716056318048165117829390724079334608801467351310163289653198229079497705208924814196675931134013792708234311994619140625 = (11255023896706268222275186793714089311712242540135437267687446154085592066083121422946771629988910216487532592568849 : Int) * 548716056318048165117829390724079334608801467351310163289653198229079497705208924814196675931134013792708234311994619140625 := rfl
  have hBridge19 : (q11EdgeS003G018082E0LogP4 * (q11EdgeS003G018082E0LogY ^ 2)) = q11EdgeS003G018082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E0LogY ^ 2) 4 q11EdgeS003G018082E0LogP4 q11EdgeS003G018082E0LogP5 q11EdgeS003G018082E0LogP4_exact hBridge19
theorem q11EdgeS003G018082E0LogP6_exact : (q11EdgeS003G018082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082E0LogP6 := by
  have hBridge1 : q11EdgeS003G018082E0LogP6 = N3.frac (1152433052753712488625427609453622714290910978459709684702577251833154679462262854582434152899027188268609396312777934825392466452249818081) (1937390662408425067386402402831130539917546999416134700404813746380287826647481856124865003738644286914184003157083409945517491247805629785400390625) := rfl
  have hBridge2 : q11EdgeS003G018082E0LogP5 = N3.frac (11255023896706268222275186793714089311712242540135437267687446154085592066083121422946771629988910216487532592568849) (548716056318048165117829390724079334608801467351310163289653198229079497705208924814196675931134013792708234311994619140625) := rfl
  have hBridge3 : q11EdgeS003G018082E0LogY = N3.frac (-319988700087) (1879034555465) := rfl
  have hInt4 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319988700087 : Int) * (-319988700087 : Int) * (3530770860631550161366225 : Int) = (102392768183368033807569 : Int) * 1879034555465 * 1879034555465 := rfl
  have hBridge8 : (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) = N3.frac (102392768183368033807569) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E0LogY ^ 2) = (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) := pow_two q11EdgeS003G018082E0LogY
  have hBridge10 : (q11EdgeS003G018082E0LogY ^ 2) = N3.frac (102392768183368033807569) (3530770860631550161366225) := hBridge9.trans hBridge8
  have hInt11 : (548716056318048165117829390724079334608801467351310163289653198229079497705208924814196675931134013792708234311994619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1937390662408425067386402402831130539917546999416134700404813746380287826647481856124865003738644286914184003157083409945517491247805629785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11255023896706268222275186793714089311712242540135437267687446154085592066083121422946771629988910216487532592568849 : Int) * (102392768183368033807569 : Int) * (1937390662408425067386402402831130539917546999416134700404813746380287826647481856124865003738644286914184003157083409945517491247805629785400390625 : Int) = (1152433052753712488625427609453622714290910978459709684702577251833154679462262854582434152899027188268609396312777934825392466452249818081 : Int) * 548716056318048165117829390724079334608801467351310163289653198229079497705208924814196675931134013792708234311994619140625 * 3530770860631550161366225 := rfl
  have hBridge15 : (q11EdgeS003G018082E0LogP5 * (q11EdgeS003G018082E0LogY ^ 2)) = N3.frac (1152433052753712488625427609453622714290910978459709684702577251833154679462262854582434152899027188268609396312777934825392466452249818081) (1937390662408425067386402402831130539917546999416134700404813746380287826647481856124865003738644286914184003157083409945517491247805629785400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1937390662408425067386402402831130539917546999416134700404813746380287826647481856124865003738644286914184003157083409945517491247805629785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1937390662408425067386402402831130539917546999416134700404813746380287826647481856124865003738644286914184003157083409945517491247805629785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1152433052753712488625427609453622714290910978459709684702577251833154679462262854582434152899027188268609396312777934825392466452249818081 : Int) * 1937390662408425067386402402831130539917546999416134700404813746380287826647481856124865003738644286914184003157083409945517491247805629785400390625 = (1152433052753712488625427609453622714290910978459709684702577251833154679462262854582434152899027188268609396312777934825392466452249818081 : Int) * 1937390662408425067386402402831130539917546999416134700404813746380287826647481856124865003738644286914184003157083409945517491247805629785400390625 := rfl
  have hBridge19 : (q11EdgeS003G018082E0LogP5 * (q11EdgeS003G018082E0LogY ^ 2)) = q11EdgeS003G018082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E0LogY ^ 2) 5 q11EdgeS003G018082E0LogP5 q11EdgeS003G018082E0LogP6 q11EdgeS003G018082E0LogP5_exact hBridge19
def q11EdgeS003G018082E0LogPositive : QI := ⟨((954102456037 : Rat) / 549755813888), ((1908204912535 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082E0LogPositive_exact : logPos q11EdgeS003G018082E0LogArgument q11EdgeS003G018082E0LogK = q11EdgeS003G018082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082E0LogArgument q11EdgeS003G018082E0LogK q11EdgeS003G018082E0LogDown q11EdgeS003G018082E0LogUp q11EdgeS003G018082E0LogY q11EdgeS003G018082E0LogH0 q11EdgeS003G018082E0LogP6 q11EdgeS003G018082E0LogPositive
    q11EdgeS003G018082E0LogDown_exact q11EdgeS003G018082E0LogUp_exact q11EdgeS003G018082E0LogY_exact q11EdgeS003G018082E0LogH0_exact q11EdgeS003G018082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082E0LogDown = N3.frac (779522927689) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082E0LogUp = N3.frac (389761463845) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G018082E0LogY = N3.frac (-319988700087) (1879034555465) := rfl
  have hBridge7 : q11EdgeS003G018082E0LogH0 = N3.frac (6095260420646269997953668311552253122316735063260319423287284581804536378043912855820437048690745622674616051220478800541124) (6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875) := rfl
  have hBridge8 : q11EdgeS003G018082E0LogP6 = N3.frac (1152433052753712488625427609453622714290910978459709684702577251833154679462262854582434152899027188268609396312777934825392466452249818081) (1937390662408425067386402402831130539917546999416134700404813746380287826647481856124865003738644286914184003157083409945517491247805629785400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (779522927689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 779522927688 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1879034555465 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1879034555464 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-319988700087 : Int) * 1 < (0 : Int) * 1879034555465 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319988700086 rfl
  have hBridge16 : q11EdgeS003G018082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G018082E0LogY) = N3.frac (319988700087) (1879034555465) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-319988700087) (1879034555465))
  have hInt18 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11341620740561006924585034153994254276758464803689996840285410653052333111273180136185141245472729732163549652907722562238139049169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-319988700087 : Int) * (6095260420646269997953668311552253122316735063260319423287284581804536378043912855820437048690745622674616051220478800541124 : Int) * (11341620740561006924585034153994254276758464803689996840285410653052333111273180136185141245472729732163549652907722562238139049169921875 : Int) = (-1950414458694340753090422473066769601786119062778643324346095709687671008329974882537089503098766417066435782401866021218895220945877788 : Int) * 1879034555465 * 6035876619498529816296123297964872680696816140864411796186185180519874474757298172956163435242474151719790577431940810546875 := rfl
  have hBridge22 : (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogH0) = N3.frac (-1950414458694340753090422473066769601786119062778643324346095709687671008329974882537089503098766417066435782401866021218895220945877788) (11341620740561006924585034153994254276758464803689996840285410653052333111273180136185141245472729732163549652907722562238139049169921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11341620740561006924585034153994254276758464803689996840285410653052333111273180136185141245472729732163549652907722562238139049169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11341620740561006924585034153994254276758464803689996840285410653052333111273180136185141245472729732163549652907722562238139049169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1950414458694340753090422473066769601786119062778643324346095709687671008329974882537089503098766417066435782401866021218895220945877788 : Int) * (11341620740561006924585034153994254276758464803689996840285410653052333111273180136185141245472729732163549652907722562238139049169921875 : Int) = (-3900828917388681506180844946133539203572238125557286648692191419375342016659949765074179006197532834132871564803732042437790441891755576 : Int) * 1 * 11341620740561006924585034153994254276758464803689996840285410653052333111273180136185141245472729732163549652907722562238139049169921875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogH0)) = N3.frac (-3900828917388681506180844946133539203572238125557286648692191419375342016659949765074179006197532834132871564803732042437790441891755576) (11341620740561006924585034153994254276758464803689996840285410653052333111273180136185141245472729732163549652907722562238139049169921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1937390662408425067386402402831130539917546999416134700404813746380287826647481856124865003738644286914184003157083409945517491247805629785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3640424002100656882767171308389401231537353363801141281323720153475805389183302050785238799833179030703555654975484381772901819036202479720534186345084228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (319988700087 : Int) * (1152433052753712488625427609453622714290910978459709684702577251833154679462262854582434152899027188268609396312777934825392466452249818081 : Int) * (3640424002100656882767171308389401231537353363801141281323720153475805389183302050785238799833179030703555654975484381772901819036202479720534186345084228515625 : Int) = (368765554487953554998588354203584644658885201956359759511382324032788003689530647009339015770432712540942936913279622232673742659658175944321418873047 : Int) * 1879034555465 * 1937390662408425067386402402831130539917546999416134700404813746380287826647481856124865003738644286914184003157083409945517491247805629785400390625 := rfl
  have hBridge32 : ((-q11EdgeS003G018082E0LogY) * q11EdgeS003G018082E0LogP6) = N3.frac (368765554487953554998588354203584644658885201956359759511382324032788003689530647009339015770432712540942936913279622232673742659658175944321418873047) (3640424002100656882767171308389401231537353363801141281323720153475805389183302050785238799833179030703555654975484381772901819036202479720534186345084228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1879034555465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-319988700087 : Int) * (-319988700087 : Int) * (3530770860631550161366225 : Int) = (102392768183368033807569 : Int) * 1879034555465 * 1879034555465 := rfl
  have hBridge37 : (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) = N3.frac (102392768183368033807569) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G018082E0LogY ^ 2) = (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogY) := pow_two q11EdgeS003G018082E0LogY
  have hBridge39 : (q11EdgeS003G018082E0LogY ^ 2) = N3.frac (102392768183368033807569) (3530770860631550161366225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3530770860631550161366225 - (102392768183368033807569 : Int) * 1) * (3530770860631550161366225 : Int) = (3428378092448182127558656 : Int) * 1 * 3530770860631550161366225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G018082E0LogY ^ 2)) = N3.frac (3428378092448182127558656) (3530770860631550161366225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3640424002100656882767171308389401231537353363801141281323720153475805389183302050785238799833179030703555654975484381772901819036202479720534186345084228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3530770860631550161366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3534851279981389422106876274344250430934708434217648678635720186910969570594100825089205496364121526230780435497368493323017930053496966991818679910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3428378092448182127558656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (368765554487953554998588354203584644658885201956359759511382324032788003689530647009339015770432712540942936913279622232673742659658175944321418873047 : Int) * 3530770860631550161366225 * (3534851279981389422106876274344250430934708434217648678635720186910969570594100825089205496364121526230780435497368493323017930053496966991818679910400000000000 : Int) = (368765554487953554998588354203584644658885201956359759511382324032788003689530647009339015770432712540942936913279622232673742659658175944321418873047 : Int) * 3640424002100656882767171308389401231537353363801141281323720153475805389183302050785238799833179030703555654975484381772901819036202479720534186345084228515625 * (3428378092448182127558656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G018082E0LogY) * q11EdgeS003G018082E0LogP6) / ((1 : Rat) - (q11EdgeS003G018082E0LogY ^ 2))) = N3.frac (368765554487953554998588354203584644658885201956359759511382324032788003689530647009339015770432712540942936913279622232673742659658175944321418873047) (3534851279981389422106876274344250430934708434217648678635720186910969570594100825089205496364121526230780435497368493323017930053496966991818679910400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3534851279981389422106876274344250430934708434217648678635720186910969570594100825089205496364121526230780435497368493323017930053496966991818679910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (368765554487953554998588354203584644658885201956359759511382324032788003689530647009339015770432712540942936913279622232673742659658175944321418873047 : Int) * (1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 : Int) = (368765554487953554998588354203584644658885201956359759511382324032788003689530647009339015770432712540942936913279622232673742659658175944321418873047 : Int) * 1 * 3534851279981389422106876274344250430934708434217648678635720186910969570594100825089205496364121526230780435497368493323017930053496966991818679910400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G018082E0LogY) * q11EdgeS003G018082E0LogP6) / ((1 : Rat) - (q11EdgeS003G018082E0LogY ^ 2)))) = N3.frac (368765554487953554998588354203584644658885201956359759511382324032788003689530647009339015770432712540942936913279622232673742659658175944321418873047) (1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G018082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G018082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G018082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G018082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((389761463845 : Int) * 1099511627776 - (779522927689 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G018082E0LogUp - q11EdgeS003G018082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (779522927689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (779522927689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (779522927689 : Int) = (1 : Int) * 1099511627776 * (779522927689 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G018082E0LogUp - q11EdgeS003G018082E0LogDown) / q11EdgeS003G018082E0LogDown) = N3.frac (1) (779522927689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11341620740561006924585034153994254276758464803689996840285410653052333111273180136185141245472729732163549652907722562238139049169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (353485127998138942210687627434425043093470843421764867863572018691096957059410082508920549636412152623078043549736849332301793005349696699181867991040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3900828917388681506180844946133539203572238125557286648692191419375342016659949765074179006197532834132871564803732042437790441891755576 : Int) * 1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 - (368765554487953554998588354203584644658885201956359759511382324032788003689530647009339015770432712540942936913279622232673742659658175944321418873047 : Int) * 11341620740561006924585034153994254276758464803689996840285410653052333111273180136185141245472729732163549652907722562238139049169921875) * (353485127998138942210687627434425043093470843421764867863572018691096957059410082508920549636412152623078043549736849332301793005349696699181867991040000000000 : Int) = (-121577421917059613879350342328913415405103160473502649445035766143073797020763468686656482591115353597045121457853775524919774311021210036519673069966745184299 : Int) * 11341620740561006924585034153994254276758464803689996840285410653052333111273180136185141245472729732163549652907722562238139049169921875 * 1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082E0LogY) * q11EdgeS003G018082E0LogP6) / ((1 : Rat) - (q11EdgeS003G018082E0LogY ^ 2))))) = N3.frac (-121577421917059613879350342328913415405103160473502649445035766143073797020763468686656482591115353597045121457853775524919774311021210036519673069966745184299) (353485127998138942210687627434425043093470843421764867863572018691096957059410082508920549636412152623078043549736849332301793005349696699181867991040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G018082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (353485127998138942210687627434425043093470843421764867863572018691096957059410082508920549636412152623078043549736849332301793005349696699181867991040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17260016015534128037631231808321535307298381026453362688650977475151218606416507935005886212715437139798732595201994596303798486589340659139739648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-121577421917059613879350342328913415405103160473502649445035766143073797020763468686656482591115353597045121457853775524919774311021210036519673069966745184299 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 353485127998138942210687627434425043093470843421764867863572018691096957059410082508920549636412152623078043549736849332301793005349696699181867991040000000000) * (17260016015534128037631231808321535307298381026453362688650977475151218606416507935005886212715437139798732595201994596303798486589340659139739648000000000000000000000 : Int) = (29954796758217019695258311597228288176955979492868761119135312803179370356578070491628708602944971856186272163681810295731398499301352710828772168404768679018448386273 : Int) * 353485127998138942210687627434425043093470843421764867863572018691096957059410082508920549636412152623078043549736849332301793005349696699181867991040000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082E0LogY) * q11EdgeS003G018082E0LogP6) / ((1 : Rat) - (q11EdgeS003G018082E0LogY ^ 2))))) + ((q11EdgeS003G018082E0LogK : Rat) * L2.lo)) = N3.frac (29954796758217019695258311597228288176955979492868761119135312803179370356578070491628708602944971856186272163681810295731398499301352710828772168404768679018448386273) (17260016015534128037631231808321535307298381026453362688650977475151218606416507935005886212715437139798732595201994596303798486589340659139739648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11341620740561006924585034153994254276758464803689996840285410653052333111273180136185141245472729732163549652907722562238139049169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3900828917388681506180844946133539203572238125557286648692191419375342016659949765074179006197532834132871564803732042437790441891755576 : Int) * 1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 + (368765554487953554998588354203584644658885201956359759511382324032788003689530647009339015770432712540942936913279622232673742659658175944321418873047 : Int) * 11341620740561006924585034153994254276758464803689996840285410653052333111273180136185141245472729732163549652907722562238139049169921875) * (1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 : Int) = (-607887108847766960420844601647390368618346513049742843312459311692604337038241336054221118936898736444360182207383003798039627089758564863282013461190888175401 : Int) * 11341620740561006924585034153994254276758464803689996840285410653052333111273180136185141245472729732163549652907722562238139049169921875 * 1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082E0LogY) * q11EdgeS003G018082E0LogP6) / ((1 : Rat) - (q11EdgeS003G018082E0LogY ^ 2))))) = N3.frac (-607887108847766960420844601647390368618346513049742843312459311692604337038241336054221118936898736444360182207383003798039627089758564863282013461190888175401) (1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (779522927689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-607887108847766960420844601647390368618346513049742843312459311692604337038241336054221118936898736444360182207383003798039627089758564863282013461190888175401 : Int) * 779522927689 + (1 : Int) * 1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000) * (1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 : Int) = (-607887108845499643351376915227193259786348917127562852541351676653122426391048212061113744968289828442593964560395866165108214390499027093154404424390888175401 : Int) * 1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 * 779522927689 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082E0LogY) * q11EdgeS003G018082E0LogP6) / ((1 : Rat) - (q11EdgeS003G018082E0LogY ^ 2))))) + ((q11EdgeS003G018082E0LogUp - q11EdgeS003G018082E0LogDown) / q11EdgeS003G018082E0LogDown)) = N3.frac (-607887108845499643351376915227193259786348917127562852541351676653122426391048212061113744968289828442593964560395866165108214390499027093154404424390888175401) (1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G018082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17260016015534128037631231808321535307298381026453362688650977475151218606416507935005886212715437139798732595201994596303798486589340659139739648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-607887108845499643351376915227193259786348917127562852541351676653122426391048212061113744968289828442593964560395866165108214390499027093154404424390888175401 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000) * (17260016015534128037631231808321535307298381026453362688650977475151218606416507935005886212715437139798732595201994596303798486589340659139739648000000000000000000000 : Int) = (29954796765441613699659454891538306745045112301965116298141457497647856994573409472610496907077570398962301958344107109684883145960074154475534744777064413360066823967 : Int) * 1767425639990694711053438137172125215467354217108824339317860093455484785297050412544602748182060763115390217748684246661508965026748483495909339955200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082E0LogY) * q11EdgeS003G018082E0LogP6) / ((1 : Rat) - (q11EdgeS003G018082E0LogY ^ 2))))) + ((q11EdgeS003G018082E0LogUp - q11EdgeS003G018082E0LogDown) / q11EdgeS003G018082E0LogDown)) + ((q11EdgeS003G018082E0LogK : Rat) * L2.hi)) = N3.frac (29954796765441613699659454891538306745045112301965116298141457497647856994573409472610496907077570398962301958344107109684883145960074154475534744777064413360066823967) (17260016015534128037631231808321535307298381026453362688650977475151218606416507935005886212715437139798732595201994596303798486589340659139739648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17260016015534128037631231808321535307298381026453362688650977475151218606416507935005886212715437139798732595201994596303798486589340659139739648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1908204912074 : Int) * 17260016015534128037631231808321535307298381026453362688650977475151218606416507935005886212715437139798732595201994596303798486589340659139739648000000000000000000000 ≤ (29954796758217019695258311597228288176955979492868761119135312803179370356578070491628708602944971856186272163681810295731398499301352710828772168404768679018448386273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8310618406554797027386320734890807834617704682096531181597388152950499135923570229691284817761704271084814672752991945326857222673409407080697556315443124866643918848 rfl
  have hInt115 : (29954796758217019695258311597228288176955979492868761119135312803179370356578070491628708602944971856186272163681810295731398499301352710828772168404768679018448386273 : Int) * 1099511627776 < ((1908204912074 : Int)+1) * 17260016015534128037631231808321535307298381026453362688650977475151218606416507935005886212715437139798732595201994596303798486589340659139739648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8949397608979331010244911073430727472680676344356831507053589322200719470492937705314601394953732868713917922449002650976941263915931252059042091684556875133356081151 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082E0LogY) * q11EdgeS003G018082E0LogP6) / ((1 : Rat) - (q11EdgeS003G018082E0LogY ^ 2))))) + ((q11EdgeS003G018082E0LogK : Rat) * L2.lo))) = N3.frac (1908204912074) 1099511627776 := root129_rdn_cert (1908204912074 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17260016015534128037631231808321535307298381026453362688650977475151218606416507935005886212715437139798732595201994596303798486589340659139739648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1908204912535 : Int)-1) * 17260016015534128037631231808321535307298381026453362688650977475151218606416507935005886212715437139798732595201994596303798486589340659139739648000000000000000000000 < (29954796765441613699659454891538306745045112301965116298141457497647856994573409472610496907077570398962301958344107109684883145960074154475534744777064413360066823967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12228365060687071319255243491451671263143375011243709323379676060950752664521085015255598481058705287484827004690011440734567442585280102502859332329595216090619707391 rfl
  have hInt119 : (29954796765441613699659454891538306745045112301965116298141457497647856994573409472610496907077570398962301958344107109684883145960074154475534744777064413360066823967 : Int) * 1099511627776 ≤ (1908204912535 : Int) * 17260016015534128037631231808321535307298381026453362688650977475151218606416507935005886212715437139798732595201994596303798486589340659139739648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5031650954847056718375988316869864044155006015209653365271301414200465941895422919750287731656731852313905590511983155569231044004060556636880315670404783909380292608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082E0LogY) * q11EdgeS003G018082E0LogP6) / ((1 : Rat) - (q11EdgeS003G018082E0LogY ^ 2))))) + ((q11EdgeS003G018082E0LogUp - q11EdgeS003G018082E0LogDown) / q11EdgeS003G018082E0LogDown)) + ((q11EdgeS003G018082E0LogK : Rat) * L2.hi))) = N3.frac (1908204912535) 1099511627776 := root129_rup_cert (1908204912535 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G018082E0LogPositive.lo = N3.frac (954102456037) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G018082E0LogPositive.hi = N3.frac (1908204912535) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1908204912074 : Int) * 549755813888 = (954102456037 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082E0LogY) * q11EdgeS003G018082E0LogP6) / ((1 : Rat) - (q11EdgeS003G018082E0LogY ^ 2))))) + ((q11EdgeS003G018082E0LogK : Rat) * L2.lo))) = q11EdgeS003G018082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1908204912535 : Int) * 1099511627776 = (1908204912535 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G018082E0LogY * q11EdgeS003G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082E0LogY) * q11EdgeS003G018082E0LogP6) / ((1 : Rat) - (q11EdgeS003G018082E0LogY ^ 2))))) + ((q11EdgeS003G018082E0LogUp - q11EdgeS003G018082E0LogDown) / q11EdgeS003G018082E0LogDown)) + ((q11EdgeS003G018082E0LogK : Rat) * L2.hi))) = q11EdgeS003G018082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G018082E0LogValue : QI := ⟨((954102456037 : Rat) / 549755813888), ((1908204912535 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082E0LogValue_exact : logI q11EdgeS003G018082E0LogArgument = q11EdgeS003G018082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082E0LogArgument q11EdgeS003G018082E0LogK q11EdgeS003G018082E0LogPositive q11EdgeS003G018082E0LogValue q11EdgeS003G018082E0LogK_exact q11EdgeS003G018082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082E0LogArgument = N3.frac (146712827264550585609859343964488057395147201) (25867176864084963361486857491744580025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt7 : (0 : Int) * 25867176864084963361486857491744580025000000 < (146712827264550585609859343964488057395147201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146712827264550585609859343964488057395147200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082E0LogPositive.lo = N3.frac (954102456037) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G018082E0LogPositive.hi = N3.frac (1908204912535) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G018082E0LogValue.lo = N3.frac (954102456037) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G018082E0LogValue.hi = N3.frac (1908204912535) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (954102456037 : Int) * 549755813888 = (954102456037 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G018082E0LogPositive.lo = q11EdgeS003G018082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1908204912535 : Int) * 1099511627776 = (1908204912535 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G018082E0LogPositive.hi = q11EdgeS003G018082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082E0AtanMagnitude : Rat := ((12019086035773117093601 : Rat) / 1501465327350000000000)
def q11EdgeS003G018082E0AtanReduced : Rat := ((1501465327350000000000 : Rat) / 12019086035773117093601)
def q11EdgeS003G018082E0AtanRatio : Rat := ((1501465327350000000000 : Rat) / 12019086035773117093601)
def q11EdgeS003G018082E0AtanDown : Rat := ((137354752367 : Rat) / 1099511627776)
def q11EdgeS003G018082E0AtanUp : Rat := ((8584672023 : Rat) / 68719476736)
def q11EdgeS003G018082E0AtanIndex : Nat := 0
theorem q11EdgeS003G018082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082E0AtanArgument = q11EdgeS003G018082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082E0AtanArgument = N3.frac (12019086035773117093601) (1501465327350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (0 : Int) * 1501465327350000000000 ≤ (12019086035773117093601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12019086035773117093601 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082E0AtanMagnitude = N3.frac (12019086035773117093601) (1501465327350000000000) := rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12019086035773117093601 : Int) * 1501465327350000000000 = (12019086035773117093601 : Int) * 1501465327350000000000 := rfl
  have hBridge11 : q11EdgeS003G018082E0AtanArgument = q11EdgeS003G018082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082E0AtanMagnitude = q11EdgeS003G018082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G018082E0AtanMagnitude = N3.frac (12019086035773117093601) (1501465327350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (1 : Int) * 1501465327350000000000 < (12019086035773117093601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10517620708423117093600 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12019086035773117093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12019086035773117093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1501465327350000000000 * (12019086035773117093601 : Int) = (1501465327350000000000 : Int) * 1 * (12019086035773117093601 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082E0AtanMagnitude) = N3.frac (1501465327350000000000) (12019086035773117093601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082E0AtanReduced = N3.frac (1501465327350000000000) (12019086035773117093601) := rfl
  have hInt14 : (12019086035773117093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12019086035773117093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1501465327350000000000 : Int) * 12019086035773117093601 = (1501465327350000000000 : Int) * 12019086035773117093601 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082E0AtanMagnitude) = q11EdgeS003G018082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082E0AtanIndex_exact : atIdx q11EdgeS003G018082E0AtanReduced = q11EdgeS003G018082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G018082E0AtanReduced = N3.frac (1501465327350000000000) (12019086035773117093601) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12019086035773117093601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12019086035773117093600 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1501465327350000000000 : Int) * 8 < (1 : Int) * 12019086035773117093601 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7363416973117093600 rfl
  have hBridge13 : q11EdgeS003G018082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G018082E0AtanIndex]
theorem q11EdgeS003G018082E0AtanRatio_exact : (q11EdgeS003G018082E0AtanReduced - (q11EdgeS003G018082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082E0AtanReduced * ((q11EdgeS003G018082E0AtanIndex : Rat) / 4)) = q11EdgeS003G018082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G018082E0AtanReduced = N3.frac (1501465327350000000000) (12019086035773117093601) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G018082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G018082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G018082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12019086035773117093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12019086035773117093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1501465327350000000000 : Int) * 1 - (0 : Int) * 12019086035773117093601) * (12019086035773117093601 : Int) = (1501465327350000000000 : Int) * 12019086035773117093601 * 1 := rfl
  have hBridge16 : (q11EdgeS003G018082E0AtanReduced - ((q11EdgeS003G018082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1501465327350000000000) (12019086035773117093601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12019086035773117093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1501465327350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12019086035773117093601 * 1 := rfl
  have hBridge22 : (q11EdgeS003G018082E0AtanReduced * ((q11EdgeS003G018082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082E0AtanReduced * ((q11EdgeS003G018082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12019086035773117093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12019086035773117093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1501465327350000000000 : Int) * 1 * (12019086035773117093601 : Int) = (1501465327350000000000 : Int) * 12019086035773117093601 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082E0AtanReduced - ((q11EdgeS003G018082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082E0AtanReduced * ((q11EdgeS003G018082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1501465327350000000000) (12019086035773117093601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082E0AtanRatio = N3.frac (1501465327350000000000) (12019086035773117093601) := rfl
  have hInt35 : (12019086035773117093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12019086035773117093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1501465327350000000000 : Int) * 12019086035773117093601 = (1501465327350000000000 : Int) * 12019086035773117093601 := rfl
  have hBridge38 : ((q11EdgeS003G018082E0AtanReduced - ((q11EdgeS003G018082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082E0AtanReduced * ((q11EdgeS003G018082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082E0AtanDown_exact : rdn q11EdgeS003G018082E0AtanRatio = q11EdgeS003G018082E0AtanDown := by
  have hBridge1 : q11EdgeS003G018082E0AtanRatio = N3.frac (1501465327350000000000) (12019086035773117093601) := rfl
  have hInt2 : 0 < (12019086035773117093601 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (137354752367 : Int) * 12019086035773117093601 ≤ (1501465327350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2538990686339884696433 rfl
  have hInt4 : (1501465327350000000000 : Int) * 1099511627776 < ((137354752367 : Int)+1) * 12019086035773117093601 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9480095349433232397167 rfl
  have hBridge5 : (rdn q11EdgeS003G018082E0AtanRatio) = N3.frac (137354752367) 1099511627776 := root129_rdn_cert (137354752367 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082E0AtanDown = N3.frac (137354752367) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137354752367 : Int) * 1099511627776 = (137354752367 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082E0AtanRatio) = q11EdgeS003G018082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082E0AtanUp_exact : rup q11EdgeS003G018082E0AtanRatio = q11EdgeS003G018082E0AtanUp := by
  have hBridge1 : q11EdgeS003G018082E0AtanRatio = N3.frac (1501465327350000000000) (12019086035773117093601) := rfl
  have hInt2 : 0 < (12019086035773117093601 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((137354752368 : Int)-1) * 12019086035773117093601 < (1501465327350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2538990686339884696432 rfl
  have hInt4 : (1501465327350000000000 : Int) * 1099511627776 ≤ (137354752368 : Int) * 12019086035773117093601 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9480095349433232397168 rfl
  have hBridge5 : (rup q11EdgeS003G018082E0AtanRatio) = N3.frac (137354752368) 1099511627776 := root129_rup_cert (137354752368 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082E0AtanUp = N3.frac (8584672023) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137354752368 : Int) * 68719476736 = (8584672023 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082E0AtanRatio) = q11EdgeS003G018082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082E0AtanH0 : Rat := ((1271626055642780999072207242284422002037173736300789820006481906794159500160922681325553964371095623861083068587906159013299 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G018082E0AtanH1 : Rat := ((349174148303102416574716913301674760402758135732630683097743828059268952540913958093970440968316589 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G018082E0AtanH2 : Rat := ((172991406924990744410055903156326086716256501582617671223372303279142998259 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G018082E0AtanH3 : Rat := ((142954870900767867843420459899153953601621369630719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G018082E0AtanH4 : Rat := ((13128387063780721892843735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G018082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082E0AtanP1 : Rat := ((18866327997799892102689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G018082E0AtanP2 : Rat := ((355938332120568085552721186743810229721030721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G018082E0AtanP3 : Rat := ((6715249320776470312915531779217765596271149189106539222305055708769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G018082E0AtanP4 : Rat := ((126692096272771830542674417795152944337638880584230201728213326344762704925975518625779841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G018082E0AtanP5 : Rat := ((2390214643010954542641902750935476436649872801560585312114028936441493493571444938172130995904620797739878092449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G018082E0AtanP6 : Rat := ((45094573440188845882215330142500124941906923831249175823768575205986742199965867724581184609029331160602435156532874660888556943495361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G018082E0AtanH6_exact : hsum (-q11EdgeS003G018082E0AtanDown ^ 2) 6 0 = q11EdgeS003G018082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G018082E0AtanDown = N3.frac (137354752367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (137354752367 : Int) * (137354752367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18866327997799892102689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E0AtanDown ^ 2) = (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) := pow_two q11EdgeS003G018082E0AtanDown
  have hBridge8 : (q11EdgeS003G018082E0AtanDown ^ 2) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082E0AtanDown ^ 2)) = N3.frac (-18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082E0AtanH5_exact : hsum (-q11EdgeS003G018082E0AtanDown ^ 2) 5 1 = q11EdgeS003G018082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G018082E0AtanDown = N3.frac (137354752367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (137354752367 : Int) * (137354752367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18866327997799892102689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E0AtanDown ^ 2) = (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) := pow_two q11EdgeS003G018082E0AtanDown
  have hBridge8 : (q11EdgeS003G018082E0AtanDown ^ 2) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082E0AtanDown ^ 2)) = N3.frac (-18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18866327997799892102689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH6)) = q11EdgeS003G018082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082E0AtanDown ^ 2) 5 0 q11EdgeS003G018082E0AtanH6 q11EdgeS003G018082E0AtanH5 q11EdgeS003G018082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_825c2e14deb018a9 : q11EdgeS003G018082E0AtanH4 = N3.frac (13128387063780721892843735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E0AtanH4_exact : hsum (-q11EdgeS003G018082E0AtanDown ^ 2) 4 2 = q11EdgeS003G018082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G018082E0AtanDown = N3.frac (137354752367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (137354752367 : Int) * (137354752367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18866327997799892102689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E0AtanDown ^ 2) = (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) := pow_two q11EdgeS003G018082E0AtanDown
  have hBridge8 : (q11EdgeS003G018082E0AtanDown ^ 2) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082E0AtanDown ^ 2)) = N3.frac (-18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082E0AtanH4 = N3.frac (13128387063780721892843735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_825c2e14deb018a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18866327997799892102689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18866327997799892102689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH5) = N3.frac (-18866327997799892102689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18866327997799892102689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13128387063780721892843735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH5)) = N3.frac (13128387063780721892843735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13128387063780721892843735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13128387063780721892843735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH5)) = q11EdgeS003G018082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082E0AtanDown ^ 2) 4 1 q11EdgeS003G018082E0AtanH5 q11EdgeS003G018082E0AtanH4 q11EdgeS003G018082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ce589a40a0de0693 : q11EdgeS003G018082E0AtanH3 = N3.frac (142954870900767867843420459899153953601621369630719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E0AtanH3_exact : hsum (-q11EdgeS003G018082E0AtanDown ^ 2) 3 3 = q11EdgeS003G018082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G018082E0AtanDown = N3.frac (137354752367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (137354752367 : Int) * (137354752367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18866327997799892102689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E0AtanDown ^ 2) = (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) := pow_two q11EdgeS003G018082E0AtanDown
  have hBridge8 : (q11EdgeS003G018082E0AtanDown ^ 2) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082E0AtanDown ^ 2)) = N3.frac (-18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082E0AtanH3 = N3.frac (142954870900767867843420459899153953601621369630719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ce589a40a0de0693
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082E0AtanH4 = N3.frac (13128387063780721892843735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_825c2e14deb018a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18866327997799892102689 : Int) * (13128387063780721892843735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-247684456427360151249191219965437906330850303415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH4) = N3.frac (-247684456427360151249191219965437906330850303415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-247684456427360151249191219965437906330850303415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142954870900767867843420459899153953601621369630719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH4)) = N3.frac (142954870900767867843420459899153953601621369630719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142954870900767867843420459899153953601621369630719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142954870900767867843420459899153953601621369630719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH4)) = q11EdgeS003G018082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082E0AtanDown ^ 2) 3 2 q11EdgeS003G018082E0AtanH4 q11EdgeS003G018082E0AtanH3 q11EdgeS003G018082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f707c27803e276f2 : q11EdgeS003G018082E0AtanH2 = N3.frac (172991406924990744410055903156326086716256501582617671223372303279142998259) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E0AtanH2_exact : hsum (-q11EdgeS003G018082E0AtanDown ^ 2) 2 4 = q11EdgeS003G018082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G018082E0AtanDown = N3.frac (137354752367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (137354752367 : Int) * (137354752367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18866327997799892102689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E0AtanDown ^ 2) = (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) := pow_two q11EdgeS003G018082E0AtanDown
  have hBridge8 : (q11EdgeS003G018082E0AtanDown ^ 2) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082E0AtanDown ^ 2)) = N3.frac (-18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082E0AtanH2 = N3.frac (172991406924990744410055903156326086716256501582617671223372303279142998259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f707c27803e276f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082E0AtanH3 = N3.frac (142954870900767867843420459899153953601621369630719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ce589a40a0de0693
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18866327997799892102689 : Int) * (142954870900767867843420459899153953601621369630719 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-385290497613860843738109883444569270132880841613721126133342129765271913 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH3) = N3.frac (-385290497613860843738109883444569270132880841613721126133342129765271913) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-385290497613860843738109883444569270132880841613721126133342129765271913 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (172991406924990744410055903156326086716256501582617671223372303279142998259 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH3)) = N3.frac (172991406924990744410055903156326086716256501582617671223372303279142998259) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (172991406924990744410055903156326086716256501582617671223372303279142998259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (172991406924990744410055903156326086716256501582617671223372303279142998259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH3)) = q11EdgeS003G018082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082E0AtanDown ^ 2) 2 3 q11EdgeS003G018082E0AtanH3 q11EdgeS003G018082E0AtanH2 q11EdgeS003G018082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1ae458fa4fc5987f : q11EdgeS003G018082E0AtanH1 = N3.frac (349174148303102416574716913301674760402758135732630683097743828059268952540913958093970440968316589) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E0AtanH1_exact : hsum (-q11EdgeS003G018082E0AtanDown ^ 2) 1 5 = q11EdgeS003G018082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G018082E0AtanDown = N3.frac (137354752367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (137354752367 : Int) * (137354752367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18866327997799892102689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E0AtanDown ^ 2) = (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) := pow_two q11EdgeS003G018082E0AtanDown
  have hBridge8 : (q11EdgeS003G018082E0AtanDown ^ 2) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082E0AtanDown ^ 2)) = N3.frac (-18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082E0AtanH1 = N3.frac (349174148303102416574716913301674760402758135732630683097743828059268952540913958093970440968316589) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ae458fa4fc5987f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082E0AtanH2 = N3.frac (172991406924990744410055903156326086716256501582617671223372303279142998259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f707c27803e276f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-18866327997799892102689 : Int) * (172991406924990744410055903156326086716256501582617671223372303279142998259 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-3263712623847747020461668216301338506688110456217023943518037231397302212891732659818303376218451 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH2) = N3.frac (-3263712623847747020461668216301338506688110456217023943518037231397302212891732659818303376218451) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-3263712623847747020461668216301338506688110456217023943518037231397302212891732659818303376218451 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349174148303102416574716913301674760402758135732630683097743828059268952540913958093970440968316589 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH2)) = N3.frac (349174148303102416574716913301674760402758135732630683097743828059268952540913958093970440968316589) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (349174148303102416574716913301674760402758135732630683097743828059268952540913958093970440968316589 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349174148303102416574716913301674760402758135732630683097743828059268952540913958093970440968316589 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH2)) = q11EdgeS003G018082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082E0AtanDown ^ 2) 1 4 q11EdgeS003G018082E0AtanH2 q11EdgeS003G018082E0AtanH1 q11EdgeS003G018082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_574e929265d83466 : q11EdgeS003G018082E0AtanH0 = N3.frac (1271626055642780999072207242284422002037173736300789820006481906794159500160922681325553964371095623861083068587906159013299) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E0AtanH0_exact : hsum (-q11EdgeS003G018082E0AtanDown ^ 2) 0 6 = q11EdgeS003G018082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G018082E0AtanDown = N3.frac (137354752367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (137354752367 : Int) * (137354752367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18866327997799892102689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E0AtanDown ^ 2) = (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) := pow_two q11EdgeS003G018082E0AtanDown
  have hBridge8 : (q11EdgeS003G018082E0AtanDown ^ 2) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082E0AtanDown ^ 2)) = N3.frac (-18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082E0AtanH0 = N3.frac (1271626055642780999072207242284422002037173736300789820006481906794159500160922681325553964371095623861083068587906159013299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_574e929265d83466
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082E0AtanH1 = N3.frac (349174148303102416574716913301674760402758135732630683097743828059268952540913958093970440968316589) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ae458fa4fc5987f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-18866327997799892102689 : Int) * (349174148303102416574716913301674760402758135732630683097743828059268952540913958093970440968316589 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-6587634010238752807472747857068875756030631149675818844694474693461072737413710016120485502572602699689001538603850207821 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH1) = N3.frac (-6587634010238752807472747857068875756030631149675818844694474693461072737413710016120485502572602699689001538603850207821) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-6587634010238752807472747857068875756030631149675818844694474693461072737413710016120485502572602699689001538603850207821 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1271626055642780999072207242284422002037173736300789820006481906794159500160922681325553964371095623861083068587906159013299 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH1)) = N3.frac (1271626055642780999072207242284422002037173736300789820006481906794159500160922681325553964371095623861083068587906159013299) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1271626055642780999072207242284422002037173736300789820006481906794159500160922681325553964371095623861083068587906159013299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1271626055642780999072207242284422002037173736300789820006481906794159500160922681325553964371095623861083068587906159013299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082E0AtanDown ^ 2)) * q11EdgeS003G018082E0AtanH1)) = q11EdgeS003G018082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082E0AtanDown ^ 2) 0 5 q11EdgeS003G018082E0AtanH1 q11EdgeS003G018082E0AtanH0 q11EdgeS003G018082E0AtanH1_exact hBridge33
theorem q11EdgeS003G018082E0AtanP0_exact : (q11EdgeS003G018082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G018082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6531eccacebf16af : q11EdgeS003G018082E0AtanP1 = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E0AtanP1_exact : (q11EdgeS003G018082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G018082E0AtanP1 = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6531eccacebf16af
  have hBridge2 : q11EdgeS003G018082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082E0AtanDown = N3.frac (137354752367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (137354752367 : Int) * (137354752367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18866327997799892102689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E0AtanDown ^ 2) = (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) := pow_two q11EdgeS003G018082E0AtanDown
  have hBridge10 : (q11EdgeS003G018082E0AtanDown ^ 2) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18866327997799892102689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18866327997799892102689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082E0AtanP0 * (q11EdgeS003G018082E0AtanDown ^ 2)) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18866327997799892102689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18866327997799892102689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082E0AtanP0 * (q11EdgeS003G018082E0AtanDown ^ 2)) = q11EdgeS003G018082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E0AtanDown ^ 2) 0 q11EdgeS003G018082E0AtanP0 q11EdgeS003G018082E0AtanP1 q11EdgeS003G018082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ddfed9190b963510 : q11EdgeS003G018082E0AtanP2 = N3.frac (355938332120568085552721186743810229721030721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E0AtanP2_exact : (q11EdgeS003G018082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G018082E0AtanP2 = N3.frac (355938332120568085552721186743810229721030721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ddfed9190b963510
  have hBridge2 : q11EdgeS003G018082E0AtanP1 = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6531eccacebf16af
  have hBridge3 : q11EdgeS003G018082E0AtanDown = N3.frac (137354752367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (137354752367 : Int) * (137354752367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18866327997799892102689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E0AtanDown ^ 2) = (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) := pow_two q11EdgeS003G018082E0AtanDown
  have hBridge10 : (q11EdgeS003G018082E0AtanDown ^ 2) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18866327997799892102689 : Int) * (18866327997799892102689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (355938332120568085552721186743810229721030721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082E0AtanP1 * (q11EdgeS003G018082E0AtanDown ^ 2)) = N3.frac (355938332120568085552721186743810229721030721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (355938332120568085552721186743810229721030721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (355938332120568085552721186743810229721030721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082E0AtanP1 * (q11EdgeS003G018082E0AtanDown ^ 2)) = q11EdgeS003G018082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E0AtanDown ^ 2) 1 q11EdgeS003G018082E0AtanP1 q11EdgeS003G018082E0AtanP2 q11EdgeS003G018082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5990be30ab0aee65 : q11EdgeS003G018082E0AtanP3 = N3.frac (6715249320776470312915531779217765596271149189106539222305055708769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E0AtanP3_exact : (q11EdgeS003G018082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G018082E0AtanP3 = N3.frac (6715249320776470312915531779217765596271149189106539222305055708769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5990be30ab0aee65
  have hBridge2 : q11EdgeS003G018082E0AtanP2 = N3.frac (355938332120568085552721186743810229721030721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ddfed9190b963510
  have hBridge3 : q11EdgeS003G018082E0AtanDown = N3.frac (137354752367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (137354752367 : Int) * (137354752367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18866327997799892102689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E0AtanDown ^ 2) = (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) := pow_two q11EdgeS003G018082E0AtanDown
  have hBridge10 : (q11EdgeS003G018082E0AtanDown ^ 2) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (355938332120568085552721186743810229721030721 : Int) * (18866327997799892102689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6715249320776470312915531779217765596271149189106539222305055708769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082E0AtanP2 * (q11EdgeS003G018082E0AtanDown ^ 2)) = N3.frac (6715249320776470312915531779217765596271149189106539222305055708769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6715249320776470312915531779217765596271149189106539222305055708769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6715249320776470312915531779217765596271149189106539222305055708769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082E0AtanP2 * (q11EdgeS003G018082E0AtanDown ^ 2)) = q11EdgeS003G018082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E0AtanDown ^ 2) 2 q11EdgeS003G018082E0AtanP2 q11EdgeS003G018082E0AtanP3 q11EdgeS003G018082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0e4e38416cda7abe : q11EdgeS003G018082E0AtanP4 = N3.frac (126692096272771830542674417795152944337638880584230201728213326344762704925975518625779841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E0AtanP4_exact : (q11EdgeS003G018082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G018082E0AtanP4 = N3.frac (126692096272771830542674417795152944337638880584230201728213326344762704925975518625779841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e4e38416cda7abe
  have hBridge2 : q11EdgeS003G018082E0AtanP3 = N3.frac (6715249320776470312915531779217765596271149189106539222305055708769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5990be30ab0aee65
  have hBridge3 : q11EdgeS003G018082E0AtanDown = N3.frac (137354752367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (137354752367 : Int) * (137354752367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18866327997799892102689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E0AtanDown ^ 2) = (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) := pow_two q11EdgeS003G018082E0AtanDown
  have hBridge10 : (q11EdgeS003G018082E0AtanDown ^ 2) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6715249320776470312915531779217765596271149189106539222305055708769 : Int) * (18866327997799892102689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (126692096272771830542674417795152944337638880584230201728213326344762704925975518625779841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082E0AtanP3 * (q11EdgeS003G018082E0AtanDown ^ 2)) = N3.frac (126692096272771830542674417795152944337638880584230201728213326344762704925975518625779841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126692096272771830542674417795152944337638880584230201728213326344762704925975518625779841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (126692096272771830542674417795152944337638880584230201728213326344762704925975518625779841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082E0AtanP3 * (q11EdgeS003G018082E0AtanDown ^ 2)) = q11EdgeS003G018082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E0AtanDown ^ 2) 3 q11EdgeS003G018082E0AtanP3 q11EdgeS003G018082E0AtanP4 q11EdgeS003G018082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a6f44cad6e695c92 : q11EdgeS003G018082E0AtanP5 = N3.frac (2390214643010954542641902750935476436649872801560585312114028936441493493571444938172130995904620797739878092449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E0AtanP5_exact : (q11EdgeS003G018082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G018082E0AtanP5 = N3.frac (2390214643010954542641902750935476436649872801560585312114028936441493493571444938172130995904620797739878092449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a6f44cad6e695c92
  have hBridge2 : q11EdgeS003G018082E0AtanP4 = N3.frac (126692096272771830542674417795152944337638880584230201728213326344762704925975518625779841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e4e38416cda7abe
  have hBridge3 : q11EdgeS003G018082E0AtanDown = N3.frac (137354752367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (137354752367 : Int) * (137354752367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18866327997799892102689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E0AtanDown ^ 2) = (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) := pow_two q11EdgeS003G018082E0AtanDown
  have hBridge10 : (q11EdgeS003G018082E0AtanDown ^ 2) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126692096272771830542674417795152944337638880584230201728213326344762704925975518625779841 : Int) * (18866327997799892102689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2390214643010954542641902750935476436649872801560585312114028936441493493571444938172130995904620797739878092449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082E0AtanP4 * (q11EdgeS003G018082E0AtanDown ^ 2)) = N3.frac (2390214643010954542641902750935476436649872801560585312114028936441493493571444938172130995904620797739878092449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2390214643010954542641902750935476436649872801560585312114028936441493493571444938172130995904620797739878092449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2390214643010954542641902750935476436649872801560585312114028936441493493571444938172130995904620797739878092449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082E0AtanP4 * (q11EdgeS003G018082E0AtanDown ^ 2)) = q11EdgeS003G018082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E0AtanDown ^ 2) 4 q11EdgeS003G018082E0AtanP4 q11EdgeS003G018082E0AtanP5 q11EdgeS003G018082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_12eabba548564064 : q11EdgeS003G018082E0AtanP6 = N3.frac (45094573440188845882215330142500124941906923831249175823768575205986742199965867724581184609029331160602435156532874660888556943495361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E0AtanP6_exact : (q11EdgeS003G018082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G018082E0AtanP6 = N3.frac (45094573440188845882215330142500124941906923831249175823768575205986742199965867724581184609029331160602435156532874660888556943495361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_12eabba548564064
  have hBridge2 : q11EdgeS003G018082E0AtanP5 = N3.frac (2390214643010954542641902750935476436649872801560585312114028936441493493571444938172130995904620797739878092449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a6f44cad6e695c92
  have hBridge3 : q11EdgeS003G018082E0AtanDown = N3.frac (137354752367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (137354752367 : Int) * (137354752367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18866327997799892102689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E0AtanDown ^ 2) = (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanDown) := pow_two q11EdgeS003G018082E0AtanDown
  have hBridge10 : (q11EdgeS003G018082E0AtanDown ^ 2) = N3.frac (18866327997799892102689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2390214643010954542641902750935476436649872801560585312114028936441493493571444938172130995904620797739878092449 : Int) * (18866327997799892102689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (45094573440188845882215330142500124941906923831249175823768575205986742199965867724581184609029331160602435156532874660888556943495361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082E0AtanP5 * (q11EdgeS003G018082E0AtanDown ^ 2)) = N3.frac (45094573440188845882215330142500124941906923831249175823768575205986742199965867724581184609029331160602435156532874660888556943495361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45094573440188845882215330142500124941906923831249175823768575205986742199965867724581184609029331160602435156532874660888556943495361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (45094573440188845882215330142500124941906923831249175823768575205986742199965867724581184609029331160602435156532874660888556943495361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082E0AtanP5 * (q11EdgeS003G018082E0AtanDown ^ 2)) = q11EdgeS003G018082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E0AtanDown ^ 2) 5 q11EdgeS003G018082E0AtanP5 q11EdgeS003G018082E0AtanP6 q11EdgeS003G018082E0AtanP5_exact hBridge19
def q11EdgeS003G018082E0AtanSeries : QI := ⟨((2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039 : Rat) / (6435 * 2 ^ 520)), ((2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G018082E0AtanShifted : QI := ⟨((2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039 : Rat) / (6435 * 2 ^ 520)), ((2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G018082E0AtanPositive : QI := ⟨((609396339811643497647266941732755455594103856157978051026357779418509248525514992455162945451586773627312528395162711067563401631224263959094645359539182129576234632030343651 : Rat) / (122737884521484375 * 2 ^ 520)), ((609396339812143613355809074114882078826780813616694247207781711524030740738385706180821483973925153804215077703795004364387887914152163184290236828011548569052720545881763357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G018082E0AtanValue : QI := ⟨((795230985093 : Rat) / 549755813888), ((397615492547 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ebb9bc6353f4befd : q11EdgeS003G018082E0AtanSeries.lo = N3.frac (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c94beccea75ff0b : q11EdgeS003G018082E0AtanSeries.hi = N3.frac (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E0AtanSeries_exact : atser q11EdgeS003G018082E0AtanRatio = q11EdgeS003G018082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082E0AtanRatio q11EdgeS003G018082E0AtanDown q11EdgeS003G018082E0AtanUp q11EdgeS003G018082E0AtanH0 q11EdgeS003G018082E0AtanP6 q11EdgeS003G018082E0AtanSeries
    q11EdgeS003G018082E0AtanDown_exact q11EdgeS003G018082E0AtanUp_exact q11EdgeS003G018082E0AtanH0_exact q11EdgeS003G018082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082E0AtanDown = N3.frac (137354752367) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082E0AtanUp = N3.frac (8584672023) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G018082E0AtanH0 = N3.frac (1271626055642780999072207242284422002037173736300789820006481906794159500160922681325553964371095623861083068587906159013299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_574e929265d83466
  have hBridge7 : q11EdgeS003G018082E0AtanP6 = N3.frac (45094573440188845882215330142500124941906923831249175823768575205986742199965867724581184609029331160602435156532874660888556943495361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_12eabba548564064
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (137354752367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137354752367 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G018082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (137354752367 : Int) * (1271626055642780999072207242284422002037173736300789820006481906794159500160922681325553964371095623861083068587906159013299 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (174663881976239147138775882516080755471542368078151144353504824642577752986504031543705120085286980307916441294308326842305809204728733 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanH0) = N3.frac (174663881976239147138775882516080755471542368078151144353504824642577752986504031543705120085286980307916441294308326842305809204728733) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (137354752367 : Int) * (45094573440188845882215330142500124941906923831249175823768575205986742199965867724581184609029331160602435156532874660888556943495361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6193953967972634211867214321094255483662185783603961441546575880134724990761380557162126370760735493804184187462747881340996839157783721568269487 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanP6) = N3.frac (6193953967972634211867214321094255483662185783603961441546575880134724990761380557162126370760735493804184187462747881340996839157783721568269487) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6193953967972634211867214321094255483662185783603961441546575880134724990761380557162126370760735493804184187462747881340996839157783721568269487 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6193953967972634211867214321094255483662185783603961441546575880134724990761380557162126370760735493804184187462747881340996839157783721568269487 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanP6) / (13 : Rat)) = N3.frac (6193953967972634211867214321094255483662185783603961441546575880134724990761380557162126370760735493804184187462747881340996839157783721568269487) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((174663881976239147138775882516080755471542368078151144353504824642577752986504031543705120085286980307916441294308326842305809204728733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6193953967972634211867214321094255483662185783603961441546575880134724990761380557162126370760735493804184187462747881340996839157783721568269487 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanH0) - ((q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanP6) / (13 : Rat))) = N3.frac (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((174663881976239147138775882516080755471542368078151144353504824642577752986504031543705120085286980307916441294308326842305809204728733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6193953967972634211867214321094255483662185783603961441546575880134724990761380557162126370760735493804184187462747881340996839157783721568269487 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2745023796780636979834452629462181694964467210089227875535157366457178214536544182264192902621454735178705682580600919571023548124114304408778501266772070211169 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanH0) + ((q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanP6) / (13 : Rat))) = N3.frac (2745023796780636979834452629462181694964467210089227875535157366457178214536544182264192902621454735178705682580600919571023548124114304408778501266772070211169) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8584672023 : Int) * 1099511627776 - (137354752367 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G018082E0AtanUp - q11EdgeS003G018082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2745023796780636979834452629462181694964467210089227875535157366457178214536544182264192902621454735178705682580600919571023548124114304408778501266772070211169 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanH0) + ((q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G018082E0AtanUp - q11EdgeS003G018082E0AtanDown)) = N3.frac (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G018082E0AtanSeries.lo = N3.frac (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebb9bc6353f4befd
  have hBridge52 : q11EdgeS003G018082E0AtanSeries.hi = N3.frac (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c94beccea75ff0b
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanH0) - ((q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanP6) / (13 : Rat))) = q11EdgeS003G018082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanH0) + ((q11EdgeS003G018082E0AtanDown * q11EdgeS003G018082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G018082E0AtanUp - q11EdgeS003G018082E0AtanDown)) = q11EdgeS003G018082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5d97fbfccea01e3b : q11EdgeS003G018082E0AtanShifted.lo = N3.frac (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db1f9b4a2215b231 : q11EdgeS003G018082E0AtanShifted.hi = N3.frac (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E0AtanShifted_exact : atanS q11EdgeS003G018082E0AtanReduced = q11EdgeS003G018082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082E0AtanReduced q11EdgeS003G018082E0AtanRatio q11EdgeS003G018082E0AtanIndex q11EdgeS003G018082E0AtanSeries q11EdgeS003G018082E0AtanShifted
    q11EdgeS003G018082E0AtanIndex_exact q11EdgeS003G018082E0AtanRatio_exact q11EdgeS003G018082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082E0AtanSeries.lo = N3.frac (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebb9bc6353f4befd
  have hBridge5 : q11EdgeS003G018082E0AtanSeries.hi = N3.frac (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c94beccea75ff0b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G018082E0AtanSeries.lo) = N3.frac (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G018082E0AtanSeries.hi) = N3.frac (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G018082E0AtanShifted.lo = N3.frac (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d97fbfccea01e3b
  have hBridge17 : q11EdgeS003G018082E0AtanShifted.hi = N3.frac (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db1f9b4a2215b231
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G018082E0AtanSeries.lo) = q11EdgeS003G018082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G018082E0AtanSeries.hi) = q11EdgeS003G018082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G018082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bce068b51d0b2c26 : q11EdgeS003G018082E0AtanPositive.lo = N3.frac (609396339811643497647266941732755455594103856157978051026357779418509248525514992455162945451586773627312528395162711067563401631224263959094645359539182129576234632030343651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_623890fd9395693e : q11EdgeS003G018082E0AtanPositive.hi = N3.frac (609396339812143613355809074114882078826780813616694247207781711524030740738385706180821483973925153804215077703795004364387887914152163184290236828011548569052720545881763357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E0AtanPositive_exact : atanP q11EdgeS003G018082E0AtanMagnitude = q11EdgeS003G018082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082E0AtanMagnitude q11EdgeS003G018082E0AtanReduced q11EdgeS003G018082E0AtanShifted q11EdgeS003G018082E0AtanPositive
    q11EdgeS003G018082E0AtanReduced_exact q11EdgeS003G018082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082E0AtanMagnitude = N3.frac (12019086035773117093601) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (1 : Int) * 1501465327350000000000 < (12019086035773117093601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10517620708423117093600 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082E0AtanShifted.lo = N3.frac (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d97fbfccea01e3b
  have hBridge24 : q11EdgeS003G018082E0AtanShifted.hi = N3.frac (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db1f9b4a2215b231
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2745023796800725431755736039471122273138186235266720104583206455812956889571733449403498094386928904951919253415014405872789799742446512132274721382718047493729 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (609396339811643497647266941732755455594103856157978051026357779418509248525514992455162945451586773627312528395162711067563401631224263959094645359539182129576234632030343651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082E0AtanShifted.hi) = N3.frac (609396339811643497647266941732755455594103856157978051026357779418509248525514992455162945451586773627312528395162711067563401631224263959094645359539182129576234632030343651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2745023796774504965406159721592433152786583897160402311609389444630047104415210804523339135869864230071652554441734777225435427721586717538012295382419483419039 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (609396339812143613355809074114882078826780813616694247207781711524030740738385706180821483973925153804215077703795004364387887914152163184290236828011548569052720545881763357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082E0AtanShifted.lo) = N3.frac (609396339812143613355809074114882078826780813616694247207781711524030740738385706180821483973925153804215077703795004364387887914152163184290236828011548569052720545881763357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082E0AtanPositive.lo = N3.frac (609396339811643497647266941732755455594103856157978051026357779418509248525514992455162945451586773627312528395162711067563401631224263959094645359539182129576234632030343651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bce068b51d0b2c26
  have hBridge46 : q11EdgeS003G018082E0AtanPositive.hi = N3.frac (609396339812143613355809074114882078826780813616694247207781711524030740738385706180821483973925153804215077703795004364387887914152163184290236828011548569052720545881763357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_623890fd9395693e
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (609396339811643497647266941732755455594103856157978051026357779418509248525514992455162945451586773627312528395162711067563401631224263959094645359539182129576234632030343651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (609396339811643497647266941732755455594103856157978051026357779418509248525514992455162945451586773627312528395162711067563401631224263959094645359539182129576234632030343651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082E0AtanShifted.hi) = q11EdgeS003G018082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (609396339812143613355809074114882078826780813616694247207781711524030740738385706180821483973925153804215077703795004364387887914152163184290236828011548569052720545881763357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (609396339812143613355809074114882078826780813616694247207781711524030740738385706180821483973925153804215077703795004364387887914152163184290236828011548569052720545881763357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082E0AtanShifted.lo) = q11EdgeS003G018082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082E0AtanValue_exact : atanI q11EdgeS003G018082E0AtanArgument = q11EdgeS003G018082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082E0AtanArgument q11EdgeS003G018082E0AtanMagnitude q11EdgeS003G018082E0AtanPositive q11EdgeS003G018082E0AtanValue
    q11EdgeS003G018082E0AtanMagnitude_exact q11EdgeS003G018082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082E0AtanArgument = N3.frac (12019086035773117093601) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (0 : Int) * 1501465327350000000000 ≤ (12019086035773117093601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12019086035773117093601 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082E0AtanPositive.lo = N3.frac (609396339811643497647266941732755455594103856157978051026357779418509248525514992455162945451586773627312528395162711067563401631224263959094645359539182129576234632030343651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bce068b51d0b2c26
  have hBridge10 : q11EdgeS003G018082E0AtanPositive.hi = N3.frac (609396339812143613355809074114882078826780813616694247207781711524030740738385706180821483973925153804215077703795004364387887914152163184290236828011548569052720545881763357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_623890fd9395693e
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1590461970186 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (609396339811643497647266941732755455594103856157978051026357779418509248525514992455162945451586773627312528395162711067563401631224263959094645359539182129576234632030343651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 116294228701928707969330544200086701116557365677522837996578963481522800765809710737610963379325668126490948685561805087997071766940992974500224648431330148587535535676850176 rfl
  have hInt13 : (609396339811643497647266941732755455594103856157978051026357779418509248525514992455162945451586773627312528395162711067563401631224263959094645359539182129576234632030343651 : Int) * 1099511627776 < ((1590461970186 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 304991142534304750701366969781625309773724465648219600409920635592449618831471904475865897503018196898828167561655176050889189150514457111463156852321361051412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G018082E0AtanPositive.lo) = N3.frac (1590461970186) 1099511627776 := root129_rdn_cert (1590461970186 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1590461970188 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (609396339812143613355809074114882078826780813616694247207781711524030740738385706180821483973925153804215077703795004364387887914152163184290236828011548569052720545881763357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 244891894241202812648756989325275379626424717004163402454522264733537127506253283773608228682234631159568043469689268666148967188379510367686651091223051363696921888300204031 rfl
  have hInt17 : (609396339812143613355809074114882078826780813616694247207781711524030740738385706180821483973925153804215077703795004364387887914152163184290236828011548569052720545881763357 : Int) * 1099511627776 ≤ (1590461970188 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 176393476995030646021940524656436631263857114321579035951977334340435292091028331439868632200109233865751072777527712472737293729075939718276730409529639836303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G018082E0AtanPositive.hi) = N3.frac (1590461970188) 1099511627776 := root129_rup_cert (1590461970188 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082E0AtanValue.lo = N3.frac (795230985093) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G018082E0AtanValue.hi = N3.frac (397615492547) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1590461970186 : Int) * 549755813888 = (795230985093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082E0AtanPositive.lo) = q11EdgeS003G018082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1590461970188 : Int) * 274877906944 = (397615492547 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082E0AtanPositive.hi) = q11EdgeS003G018082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082E0 : EV := ⟨⟨((125902648351 : Rat) / 1099511627776), ((125902648897 : Rat) / 1099511627776)⟩, ⟨((954102456037 : Rat) / 1099511627776), ((1908204912535 : Rat) / 2199023255552)⟩, ⟨((795230985093 : Rat) / 549755813888), ((397615492547 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G018082E0AtU_exact : edge q11EdgeS003G018082E0U q11EdgeS003G018082Y = q11EdgeS003G018082E0 := by
  refine q11Edge082_exact q11EdgeS003G018082E0U q11EdgeS003G018082Y q11EdgeS003G018082E0LogArgument q11EdgeS003G018082E0AtanArgument q11EdgeS003G018082E0LogValue q11EdgeS003G018082E0AtanValue q11EdgeS003G018082E0
    q11EdgeS003G018082E0LogArgument_exact q11EdgeS003G018082E0AtanArgument_exact q11EdgeS003G018082E0LogValue_exact q11EdgeS003G018082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082E0U = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge5 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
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
  have hInt17 : 0 < (5085978456903348245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5085978456903348244999 rfl
  have hInt18 : (0 : Int) * 5085978456903348245000 ≤ (12019086035773117093601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12019086035773117093601 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082E0LogValue.lo = N3.frac (954102456037) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G018082E0LogValue.hi = N3.frac (1908204912535) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (954102456037 : Int) * (1099511627776 : Int) = (954102456037 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E0LogValue.lo) = N3.frac (954102456037) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1908204912535 : Int) * (2199023255552 : Int) = (1908204912535 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E0LogValue.hi) = N3.frac (1908204912535) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082E0AtanValue.lo = N3.frac (795230985093) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G018082E0AtanValue.hi = N3.frac (397615492547) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((954102456037 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-145409171739 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E0LogValue.lo) - (1 : Rat)) = N3.frac (-145409171739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12019086035773117093601 : Int) * (-145409171739 : Int) * (5592092451983469093164542853120000 : Int) = (-1747685345521549881102784346942139 : Int) * 5085978456903348245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1747685345521549881102784346942139) (5592092451983469093164542853120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (795230985093 : Int) * (4368822228112085229034799104 : Int) = (1865643361486756586239921875 : Int) * 1017195691380669649 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082E0AtanValue.lo) = N3.frac (1865643361486756586239921875) (4368822228112085229034799104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1747685345521549881102784346942139 : Int) * 4368822228112085229034799104 + (1865643361486756586239921875 : Int) * 5592092451983469093164542853120000) * (5592092451983469093164542853120000 : Int) = (640338157181498549284315653057861 : Int) * 5592092451983469093164542853120000 * 4368822228112085229034799104 := rfl
  have hBridge57 : ((q11EdgeS003G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082E0AtanValue.lo)) = N3.frac (640338157181498549284315653057861) (5592092451983469093164542853120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1908204912535 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-290818343017 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E0LogValue.hi) - (1 : Rat)) = N3.frac (-290818343017) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12019086035773117093601 : Int) * (-290818343017 : Int) * (11184184903966938186329085706240000 : Int) = (-3495370685502301099714161713734217 : Int) * 5085978456903348245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3495370685502301099714161713734217) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2184411114056042614517399552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (397615492547 : Int) * (2184411114056042614517399552 : Int) = (932821680744551312906953125 : Int) * 1017195691380669649 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082E0AtanValue.hi) = N3.frac (932821680744551312906953125) (2184411114056042614517399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2184411114056042614517399552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3495370685502301099714161713734217 : Int) * 2184411114056042614517399552 + (932821680744551312906953125 : Int) * 11184184903966938186329085706240000) * (11184184903966938186329085706240000 : Int) = (1280676319909801622369438286265783 : Int) * 11184184903966938186329085706240000 * 2184411114056042614517399552 := rfl
  have hBridge77 : ((q11EdgeS003G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082E0AtanValue.hi)) = N3.frac (1280676319909801622369438286265783) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5592092451983469093164542853120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (125902648351 : Int) * 5592092451983469093164542853120000 ≤ (640338157181498549284315653057861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1357552492808166901807616817627136 rfl
  have hInt80 : (640338157181498549284315653057861 : Int) * 1099511627776 < ((125902648351 : Int)+1) * 5592092451983469093164542853120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4234539959175302191356926035492863 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082E0AtanValue.lo))) = N3.frac (125902648351) 1099511627776 := root129_rdn_cert (125902648351 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11184184903966938186329085706240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((125902648897 : Int)-1) * 11184184903966938186329085706240000 < (1280676319909801622369438286265783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6110403243140839381440014590148607 rfl
  have hInt84 : (1280676319909801622369438286265783 : Int) * 1099511627776 ≤ (125902648897 : Int) * 11184184903966938186329085706240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5073781660826098804889071116091392 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082E0AtanValue.hi))) = N3.frac (125902648897) 1099511627776 := root129_rup_cert (125902648897 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082E0.g.lo = N3.frac (125902648351) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (125902648351 : Int) * 1099511627776 = (125902648351 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082E0AtanValue.lo))) = q11EdgeS003G018082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082E0.g.hi = N3.frac (125902648897) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (125902648897 : Int) * 1099511627776 = (125902648897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082E0AtanValue.hi))) = q11EdgeS003G018082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082E0.l.lo = N3.frac (954102456037) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (954102456037 : Int) * 1099511627776 = (954102456037 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E0LogValue.lo) = q11EdgeS003G018082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082E0.l.hi = N3.frac (1908204912535) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1908204912535 : Int) * 2199023255552 = (1908204912535 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E0LogValue.hi) = q11EdgeS003G018082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082E0.a.lo = N3.frac (795230985093) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (795230985093 : Int) * 549755813888 = (795230985093 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G018082E0AtanValue.lo = q11EdgeS003G018082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082E0.a.hi = N3.frac (397615492547) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (397615492547 : Int) * 274877906944 = (397615492547 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G018082E0AtanValue.hi = q11EdgeS003G018082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082E0_exact : edge (q11EdgeS003G018082X) q11EdgeS003G018082Y = q11EdgeS003G018082E0 := by
  rw [q11EdgeS003G018082E0U_exact]
  exact q11EdgeS003G018082E0AtU_exact

end Li2Lean.P0.Q11Data
end
