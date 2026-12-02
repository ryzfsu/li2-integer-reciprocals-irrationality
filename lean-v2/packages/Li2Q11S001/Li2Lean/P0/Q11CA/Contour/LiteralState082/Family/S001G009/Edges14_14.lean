/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G009.Coordinates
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
def q11EdgeS001G009082E0U : Rat := ((12030916453220291240521 : Rat) / 5007214026496063645000)
def q11EdgeS001G009082E0LogArgument : Rat := ((144932106086106749032842786614676281072351441 : Rat) / 25072192307138922358311448679890686025000000)
def q11EdgeS001G009082E0AtanArgument : Rat := ((12030916453220291240521 : Rat) / 434919971650000000000)
theorem q11EdgeS001G009082E0U_exact : q11EdgeS001G009082X = q11EdgeS001G009082E0U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : q11EdgeS001G009082E0U = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12030916453220291240521 : Int) * 5007214026496063645000 = (12030916453220291240521 : Int) * 5007214026496063645000 := rfl
  have hBridge6 : q11EdgeS001G009082X = q11EdgeS001G009082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G009082E0LogArgument_exact : q11EdgeS001G009082E0U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082E0LogArgument := by
  have hBridge1 : q11EdgeS001G009082E0U = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hInt2 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12030916453220291240521 : Int) * (12030916453220291240521 : Int) * (25072192307138922358311448679890686025000000 : Int) = (144742950704366712229120286614676281072351441 : Int) * 5007214026496063645000 * 5007214026496063645000 := rfl
  have hBridge6 : (q11EdgeS001G009082E0U * q11EdgeS001G009082E0U) = N3.frac (144742950704366712229120286614676281072351441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E0U ^ 2) = (q11EdgeS001G009082E0U * q11EdgeS001G009082E0U) := pow_two q11EdgeS001G009082E0U
  have hBridge8 : (q11EdgeS001G009082E0U ^ 2) = N3.frac (144742950704366712229120286614676281072351441) (25072192307138922358311448679890686025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt10 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86983994330000000 : Int) * (86983994330000000 : Int) * (1002887692285556894332457947195627441 : Int) = (7566215269601472148900000000000000 : Int) * 1001442805299212729 * 1001442805299212729 := rfl
  have hBridge14 : (q11EdgeS001G009082Y * q11EdgeS001G009082Y) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G009082Y ^ 2) = (q11EdgeS001G009082Y * q11EdgeS001G009082Y) := pow_two q11EdgeS001G009082Y
  have hBridge16 : (q11EdgeS001G009082Y ^ 2) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := hBridge15.trans hBridge14
  have hInt17 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144742950704366712229120286614676281072351441 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 25072192307138922358311448679890686025000000) * (25072192307138922358311448679890686025000000 : Int) = (144932106086106749032842786614676281072351441 : Int) * 25072192307138922358311448679890686025000000 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082E0U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (144932106086106749032842786614676281072351441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082E0LogArgument = N3.frac (144932106086106749032842786614676281072351441) (25072192307138922358311448679890686025000000) := rfl
  have hInt23 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144932106086106749032842786614676281072351441 : Int) * 25072192307138922358311448679890686025000000 = (144932106086106749032842786614676281072351441 : Int) * 25072192307138922358311448679890686025000000 := rfl
  have hBridge26 : ((q11EdgeS001G009082E0U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082E0AtanArgument_exact : q11EdgeS001G009082E0U / q11EdgeS001G009082Y = q11EdgeS001G009082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G009082E0U = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12030916453220291240521 : Int) * 1001442805299212729 * (434919971650000000000 : Int) = (12030916453220291240521 : Int) * 5007214026496063645000 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082E0U / q11EdgeS001G009082Y) = N3.frac (12030916453220291240521) (434919971650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082E0AtanArgument = N3.frac (12030916453220291240521) (434919971650000000000) := rfl
  have hInt10 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12030916453220291240521 : Int) * 434919971650000000000 = (12030916453220291240521 : Int) * 434919971650000000000 := rfl
  have hBridge13 : (q11EdgeS001G009082E0U / q11EdgeS001G009082Y) = q11EdgeS001G009082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082E0LogK : Int := 3
def q11EdgeS001G009082E0LogDown : Rat := ((794478470049 : Rat) / 1099511627776)
def q11EdgeS001G009082E0LogUp : Rat := ((397239235025 : Rat) / 549755813888)
def q11EdgeS001G009082E0LogY : Rat := ((-305033157727 : Rat) / 1893990097825)
theorem q11EdgeS001G009082E0LogK_exact : logRed q11EdgeS001G009082E0LogArgument = q11EdgeS001G009082E0LogK := by
  have hBridge1 : q11EdgeS001G009082E0LogArgument = N3.frac (144932106086106749032842786614676281072351441) (25072192307138922358311448679890686025000000) := rfl
  have hInt2 : (25072192307138922358311448679890686025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2560778445608796977067467321746816757701839 : Int) * 144932106086106749032842786614676281072351441 + (14802814560269369070184038998803148878912756 : Int) * 25072192307138922358311448679890686025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082E0LogArgument.num = (144932106086106749032842786614676281072351441 : Int) ∧ q11EdgeS001G009082E0LogArgument.den = (25072192307138922358311448679890686025000000 : Nat) := N3.canonical hInt2 (-2560778445608796977067467321746816757701839) (14802814560269369070184038998803148878912756) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144932106086106749032842786614676281072351441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144932106086106749032842786614676281072351441 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144932106086106749032842786614676281072351441 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25072192307138922358311448679890686025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25072192307138922358311448679890686025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25072192307138922358311448679890686025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100288769228555689433245794719562744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144932106086106749032842786614676281072351441 : Int) * 1 * (100288769228555689433245794719562744100000000 : Int) = (144932106086106749032842786614676281072351441 : Int) * 25072192307138922358311448679890686025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G009082E0LogArgument / pow2z (2 : Int)) = N3.frac (144932106086106749032842786614676281072351441) (100288769228555689433245794719562744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100288769228555689433245794719562744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100288769228555689433245794719562744099999999 rfl
  have hInt41 : (4 : Int) * 100288769228555689433245794719562744100000000 < (144932106086106749032842786614676281072351441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33641241344097489365545180965777866817054322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G009082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G009082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144932106086106749032842786614676281072351441 : Int) - (Nat.log2 25072192307138922358311448679890686025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G009082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G009082E0LogDown_exact : rdn (q11EdgeS001G009082E0LogArgument / pow2z q11EdgeS001G009082E0LogK) = q11EdgeS001G009082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G009082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G009082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E0LogArgument = N3.frac (144932106086106749032842786614676281072351441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200577538457111378866491589439125488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144932106086106749032842786614676281072351441 : Int) * 1 * (200577538457111378866491589439125488200000000 : Int) = (144932106086106749032842786614676281072351441 : Int) * 25072192307138922358311448679890686025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082E0LogArgument / pow2z q11EdgeS001G009082E0LogK) = N3.frac (144932106086106749032842786614676281072351441) (200577538457111378866491589439125488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200577538457111378866491589439125488200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794478470049 : Int) * 200577538457111378866491589439125488200000000 ≤ (144932106086106749032842786614676281072351441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138839761761456185479878407503028800049225216 rfl
  have hInt18 : (144932106086106749032842786614676281072351441 : Int) * 1099511627776 < ((794478470049 : Int)+1) * 200577538457111378866491589439125488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61737776695655193386613181936096688150774783 rfl
  have hBridge19 : (rdn (q11EdgeS001G009082E0LogArgument / pow2z q11EdgeS001G009082E0LogK)) = N3.frac (794478470049) 1099511627776 := root129_rdn_cert (794478470049 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082E0LogDown = N3.frac (794478470049) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794478470049 : Int) * 1099511627776 = (794478470049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G009082E0LogArgument / pow2z q11EdgeS001G009082E0LogK)) = q11EdgeS001G009082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082E0LogUp_exact : rup (q11EdgeS001G009082E0LogArgument / pow2z q11EdgeS001G009082E0LogK) = q11EdgeS001G009082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G009082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G009082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E0LogArgument = N3.frac (144932106086106749032842786614676281072351441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200577538457111378866491589439125488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144932106086106749032842786614676281072351441 : Int) * 1 * (200577538457111378866491589439125488200000000 : Int) = (144932106086106749032842786614676281072351441 : Int) * 25072192307138922358311448679890686025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082E0LogArgument / pow2z q11EdgeS001G009082E0LogK) = N3.frac (144932106086106749032842786614676281072351441) (200577538457111378866491589439125488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200577538457111378866491589439125488200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794478470050 : Int)-1) * 200577538457111378866491589439125488200000000 < (144932106086106749032842786614676281072351441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138839761761456185479878407503028800049225215 rfl
  have hInt18 : (144932106086106749032842786614676281072351441 : Int) * 1099511627776 ≤ (794478470050 : Int) * 200577538457111378866491589439125488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61737776695655193386613181936096688150774784 rfl
  have hBridge19 : (rup (q11EdgeS001G009082E0LogArgument / pow2z q11EdgeS001G009082E0LogK)) = N3.frac (794478470050) 1099511627776 := root129_rup_cert (794478470050 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082E0LogUp = N3.frac (397239235025) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794478470050 : Int) * 549755813888 = (397239235025 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G009082E0LogArgument / pow2z q11EdgeS001G009082E0LogK)) = q11EdgeS001G009082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082E0LogY_exact : logCoordinate q11EdgeS001G009082E0LogDown = q11EdgeS001G009082E0LogY := by
  have hBridge1 : q11EdgeS001G009082E0LogDown = N3.frac (794478470049) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((794478470049 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-305033157727 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082E0LogDown - (1 : Rat)) = N3.frac (-305033157727) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((794478470049 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1893990097825 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082E0LogDown + (1 : Rat)) = N3.frac (1893990097825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-305033157727 : Int) * 1099511627776 * (1893990097825 : Int) = (-305033157727 : Int) * 1099511627776 * (1893990097825 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082E0LogDown - (1 : Rat)) / (q11EdgeS001G009082E0LogDown + (1 : Rat))) = N3.frac (-305033157727) (1893990097825) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082E0LogDown = ((q11EdgeS001G009082E0LogDown - (1 : Rat)) / (q11EdgeS001G009082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082E0LogDown = N3.frac (-305033157727) (1893990097825) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082E0LogY = N3.frac (-305033157727) (1893990097825) := rfl
  have hInt23 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-305033157727 : Int) * 1893990097825 = (-305033157727 : Int) * 1893990097825 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082E0LogDown = q11EdgeS001G009082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082E0LogH0 : Rat := ((59321217124853554121606394064878884314039190979423383223064845401887588518530009530078857675515826425431987894548886488279716 : Rat) / 58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875)
def q11EdgeS001G009082E0LogH1 : Rat := ((5550961524683350811641548141410247530220580201725621296764773052045920606169324275621942395699326529 : Rat) / 16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875)
def q11EdgeS001G009082E0LogH2 : Rat := ((931251075729481895083810022233027802633769335682585808602841576112086489376 : Rat) / 4569844465717846286422357888795170223212156147264704436276069645481201171875)
def q11EdgeS001G009082E0LogH3 : Rat := ((185739592293044937300882333864155014653684797460569 : Rat) / 1273931308127343283433493210101932812177396226171875)
def q11EdgeS001G009082E0LogH4 : Rat := ((40296590443066827505295636 : Rat) / 355132650575256153903331875)
def q11EdgeS001G009082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082E0LogP1 : Rat := ((93045227312904859806529 : Rat) / 3587198490659153069730625)
def q11EdgeS001G009082E0LogP2 : Rat := ((8657414325710136518112785064709567699311027841 : Rat) / 12867993011387305893267608182847806183610062890625)
def q11EdgeS001G009082E0LogP3 : Rat := ((805531083877698604402159758719614068241501911428179397690803392573889 : Rat) / 46160045108261073600225837260557274981940971184491964002788582277587890625)
def q11EdgeS001G009082E0LogP4 : Rat := ((74950822807011097754734788644082676639428404767663994643279335657811478868023354035877121281 : Rat) / 165585244141112545176523393954103779996289311905261054454716623485349101858253632199267730712890625)
def q11EdgeS001G009082E0LogP5 : Rat := ((6973816345367601484920292656282054138783198540381474583053091682781613131751548370108914336948395069959143128643649 : Rat) / 593987137858426290954990824469943104100722181706463460409807184945326777115446293522473254908738977812813649082183837890625)
def q11EdgeS001G009082E0LogP6 : Rat := ((648880327093179904473675476130357761253322542280694982520650714873868941780084092303702272523972117211517974036651467121460599992324584321 : Rat) / 2130749764396697069989933373293516805061216884578661040044016306101796216841973616644117609283999563662640258651936189165752267484724521636962890625)
theorem q11EdgeS001G009082E0LogH6_exact : hsum (q11EdgeS001G009082E0LogY ^ 2) 6 0 = q11EdgeS001G009082E0LogH6 := by
  have hBridge1 : q11EdgeS001G009082E0LogY = N3.frac (-305033157727) (1893990097825) := rfl
  have hInt2 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305033157727 : Int) * (-305033157727 : Int) * (3587198490659153069730625 : Int) = (93045227312904859806529 : Int) * 1893990097825 * 1893990097825 := rfl
  have hBridge6 : (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) = N3.frac (93045227312904859806529) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E0LogY ^ 2) = (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) := pow_two q11EdgeS001G009082E0LogY
  have hBridge8 : (q11EdgeS001G009082E0LogY ^ 2) = N3.frac (93045227312904859806529) (3587198490659153069730625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082E0LogH5_exact : hsum (q11EdgeS001G009082E0LogY ^ 2) 5 1 = q11EdgeS001G009082E0LogH5 := by
  have hBridge1 : q11EdgeS001G009082E0LogY = N3.frac (-305033157727) (1893990097825) := rfl
  have hInt2 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305033157727 : Int) * (-305033157727 : Int) * (3587198490659153069730625 : Int) = (93045227312904859806529 : Int) * 1893990097825 * 1893990097825 := rfl
  have hBridge6 : (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) = N3.frac (93045227312904859806529) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E0LogY ^ 2) = (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) := pow_two q11EdgeS001G009082E0LogY
  have hBridge8 : (q11EdgeS001G009082E0LogY ^ 2) = N3.frac (93045227312904859806529) (3587198490659153069730625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93045227312904859806529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3587198490659153069730625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH6)) = q11EdgeS001G009082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082E0LogY ^ 2) 5 0 q11EdgeS001G009082E0LogH6 q11EdgeS001G009082E0LogH5 q11EdgeS001G009082E0LogH6_exact hBridge32
theorem q11EdgeS001G009082E0LogH4_exact : hsum (q11EdgeS001G009082E0LogY ^ 2) 4 2 = q11EdgeS001G009082E0LogH4 := by
  have hBridge1 : q11EdgeS001G009082E0LogY = N3.frac (-305033157727) (1893990097825) := rfl
  have hInt2 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305033157727 : Int) * (-305033157727 : Int) * (3587198490659153069730625 : Int) = (93045227312904859806529 : Int) * 1893990097825 * 1893990097825 := rfl
  have hBridge6 : (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) = N3.frac (93045227312904859806529) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E0LogY ^ 2) = (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) := pow_two q11EdgeS001G009082E0LogY
  have hBridge8 : (q11EdgeS001G009082E0LogY ^ 2) = N3.frac (93045227312904859806529) (3587198490659153069730625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E0LogH4 = N3.frac (40296590443066827505295636) (355132650575256153903331875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39459183397250683767036875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93045227312904859806529 : Int) * (1 : Int) * (39459183397250683767036875 : Int) = (93045227312904859806529 : Int) * 3587198490659153069730625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH5) = N3.frac (93045227312904859806529) (39459183397250683767036875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39459183397250683767036875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355132650575256153903331875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39459183397250683767036875 + (93045227312904859806529 : Int) * 9) * (355132650575256153903331875 : Int) = (40296590443066827505295636 : Int) * 9 * 39459183397250683767036875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH5)) = N3.frac (40296590443066827505295636) (355132650575256153903331875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355132650575256153903331875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355132650575256153903331875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40296590443066827505295636 : Int) * 355132650575256153903331875 = (40296590443066827505295636 : Int) * 355132650575256153903331875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH5)) = q11EdgeS001G009082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082E0LogY ^ 2) 4 1 q11EdgeS001G009082E0LogH5 q11EdgeS001G009082E0LogH4 q11EdgeS001G009082E0LogH5_exact hBridge32
theorem q11EdgeS001G009082E0LogH3_exact : hsum (q11EdgeS001G009082E0LogY ^ 2) 3 3 = q11EdgeS001G009082E0LogH3 := by
  have hBridge1 : q11EdgeS001G009082E0LogY = N3.frac (-305033157727) (1893990097825) := rfl
  have hInt2 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305033157727 : Int) * (-305033157727 : Int) * (3587198490659153069730625 : Int) = (93045227312904859806529 : Int) * 1893990097825 * 1893990097825 := rfl
  have hBridge6 : (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) = N3.frac (93045227312904859806529) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E0LogY ^ 2) = (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) := pow_two q11EdgeS001G009082E0LogY
  have hBridge8 : (q11EdgeS001G009082E0LogY ^ 2) = N3.frac (93045227312904859806529) (3587198490659153069730625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E0LogH3 = N3.frac (185739592293044937300882333864155014653684797460569) (1273931308127343283433493210101932812177396226171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082E0LogH4 = N3.frac (40296590443066827505295636) (355132650575256153903331875) := rfl
  have hInt19 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355132650575256153903331875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1273931308127343283433493210101932812177396226171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93045227312904859806529 : Int) * (40296590443066827505295636 : Int) * (1273931308127343283433493210101932812177396226171875 : Int) = (3749405417710182524669018135307470056913908007444 : Int) * 3587198490659153069730625 * 355132650575256153903331875 := rfl
  have hBridge23 : ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH4) = N3.frac (3749405417710182524669018135307470056913908007444) (1273931308127343283433493210101932812177396226171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1273931308127343283433493210101932812177396226171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1273931308127343283433493210101932812177396226171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1273931308127343283433493210101932812177396226171875 + (3749405417710182524669018135307470056913908007444 : Int) * 7) * (1273931308127343283433493210101932812177396226171875 : Int) = (185739592293044937300882333864155014653684797460569 : Int) * 7 * 1273931308127343283433493210101932812177396226171875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH4)) = N3.frac (185739592293044937300882333864155014653684797460569) (1273931308127343283433493210101932812177396226171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1273931308127343283433493210101932812177396226171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1273931308127343283433493210101932812177396226171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185739592293044937300882333864155014653684797460569 : Int) * 1273931308127343283433493210101932812177396226171875 = (185739592293044937300882333864155014653684797460569 : Int) * 1273931308127343283433493210101932812177396226171875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH4)) = q11EdgeS001G009082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082E0LogY ^ 2) 3 2 q11EdgeS001G009082E0LogH4 q11EdgeS001G009082E0LogH3 q11EdgeS001G009082E0LogH4_exact hBridge32
theorem q11EdgeS001G009082E0LogH2_exact : hsum (q11EdgeS001G009082E0LogY ^ 2) 2 4 = q11EdgeS001G009082E0LogH2 := by
  have hBridge1 : q11EdgeS001G009082E0LogY = N3.frac (-305033157727) (1893990097825) := rfl
  have hInt2 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305033157727 : Int) * (-305033157727 : Int) * (3587198490659153069730625 : Int) = (93045227312904859806529 : Int) * 1893990097825 * 1893990097825 := rfl
  have hBridge6 : (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) = N3.frac (93045227312904859806529) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E0LogY ^ 2) = (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) := pow_two q11EdgeS001G009082E0LogY
  have hBridge8 : (q11EdgeS001G009082E0LogY ^ 2) = N3.frac (93045227312904859806529) (3587198490659153069730625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E0LogH2 = N3.frac (931251075729481895083810022233027802633769335682585808602841576112086489376) (4569844465717846286422357888795170223212156147264704436276069645481201171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082E0LogH3 = N3.frac (185739592293044937300882333864155014653684797460569) (1273931308127343283433493210101932812177396226171875) := rfl
  have hInt19 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1273931308127343283433493210101932812177396226171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4569844465717846286422357888795170223212156147264704436276069645481201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93045227312904859806529 : Int) * (185739592293044937300882333864155014653684797460569 : Int) * (4569844465717846286422357888795170223212156147264704436276069645481201171875 : Int) = (17282182585912637799338444473993757991338106229644921347627647015846255001 : Int) * 3587198490659153069730625 * 1273931308127343283433493210101932812177396226171875 := rfl
  have hBridge23 : ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH3) = N3.frac (17282182585912637799338444473993757991338106229644921347627647015846255001) (4569844465717846286422357888795170223212156147264704436276069645481201171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4569844465717846286422357888795170223212156147264704436276069645481201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4569844465717846286422357888795170223212156147264704436276069645481201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4569844465717846286422357888795170223212156147264704436276069645481201171875 + (17282182585912637799338444473993757991338106229644921347627647015846255001 : Int) * 5) * (4569844465717846286422357888795170223212156147264704436276069645481201171875 : Int) = (931251075729481895083810022233027802633769335682585808602841576112086489376 : Int) * 5 * 4569844465717846286422357888795170223212156147264704436276069645481201171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH3)) = N3.frac (931251075729481895083810022233027802633769335682585808602841576112086489376) (4569844465717846286422357888795170223212156147264704436276069645481201171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4569844465717846286422357888795170223212156147264704436276069645481201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4569844465717846286422357888795170223212156147264704436276069645481201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (931251075729481895083810022233027802633769335682585808602841576112086489376 : Int) * 4569844465717846286422357888795170223212156147264704436276069645481201171875 = (931251075729481895083810022233027802633769335682585808602841576112086489376 : Int) * 4569844465717846286422357888795170223212156147264704436276069645481201171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH3)) = q11EdgeS001G009082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082E0LogY ^ 2) 2 3 q11EdgeS001G009082E0LogH3 q11EdgeS001G009082E0LogH2 q11EdgeS001G009082E0LogH3_exact hBridge32
theorem q11EdgeS001G009082E0LogH1_exact : hsum (q11EdgeS001G009082E0LogY ^ 2) 1 5 = q11EdgeS001G009082E0LogH1 := by
  have hBridge1 : q11EdgeS001G009082E0LogY = N3.frac (-305033157727) (1893990097825) := rfl
  have hInt2 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305033157727 : Int) * (-305033157727 : Int) * (3587198490659153069730625 : Int) = (93045227312904859806529 : Int) * 1893990097825 * 1893990097825 := rfl
  have hBridge6 : (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) = N3.frac (93045227312904859806529) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E0LogY ^ 2) = (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) := pow_two q11EdgeS001G009082E0LogY
  have hBridge8 : (q11EdgeS001G009082E0LogY ^ 2) = N3.frac (93045227312904859806529) (3587198490659153069730625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E0LogH1 = N3.frac (5550961524683350811641548141410247530220580201725621296764773052045920606169324275621942395699326529) (16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082E0LogH2 = N3.frac (931251075729481895083810022233027802633769335682585808602841576112086489376) (4569844465717846286422357888795170223212156147264704436276069645481201171875) := rfl
  have hInt19 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4569844465717846286422357888795170223212156147264704436276069645481201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93045227312904859806529 : Int) * (931251075729481895083810022233027802633769335682585808602841576112086489376 : Int) * (16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875 : Int) = (86648468026636820816276140924822790343032908852006499759124477029400244846954413046107282173935904 : Int) * 3587198490659153069730625 * 4569844465717846286422357888795170223212156147264704436276069645481201171875 := rfl
  have hBridge23 : ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH2) = N3.frac (86648468026636820816276140924822790343032908852006499759124477029400244846954413046107282173935904) (16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875 + (86648468026636820816276140924822790343032908852006499759124477029400244846954413046107282173935904 : Int) * 3) * (16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875 : Int) = (5550961524683350811641548141410247530220580201725621296764773052045920606169324275621942395699326529 : Int) * 3 * 16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH2)) = N3.frac (5550961524683350811641548141410247530220580201725621296764773052045920606169324275621942395699326529) (16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5550961524683350811641548141410247530220580201725621296764773052045920606169324275621942395699326529 : Int) * 16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875 = (5550961524683350811641548141410247530220580201725621296764773052045920606169324275621942395699326529 : Int) * 16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH2)) = q11EdgeS001G009082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082E0LogY ^ 2) 1 4 q11EdgeS001G009082E0LogH2 q11EdgeS001G009082E0LogH1 q11EdgeS001G009082E0LogH2_exact hBridge32
theorem q11EdgeS001G009082E0LogH0_exact : hsum (q11EdgeS001G009082E0LogY ^ 2) 0 6 = q11EdgeS001G009082E0LogH0 := by
  have hBridge1 : q11EdgeS001G009082E0LogY = N3.frac (-305033157727) (1893990097825) := rfl
  have hInt2 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305033157727 : Int) * (-305033157727 : Int) * (3587198490659153069730625 : Int) = (93045227312904859806529 : Int) * 1893990097825 * 1893990097825 := rfl
  have hBridge6 : (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) = N3.frac (93045227312904859806529) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E0LogY ^ 2) = (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) := pow_two q11EdgeS001G009082E0LogY
  have hBridge8 : (q11EdgeS001G009082E0LogY ^ 2) = N3.frac (93045227312904859806529) (3587198490659153069730625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E0LogH0 = N3.frac (59321217124853554121606394064878884314039190979423383223064845401887588518530009530078857675515826425431987894548886488279716) (58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082E0LogH1 = N3.frac (5550961524683350811641548141410247530220580201725621296764773052045920606169324275621942395699326529) (16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875) := rfl
  have hInt19 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93045227312904859806529 : Int) * (5550961524683350811641548141410247530220580201725621296764773052045920606169324275621942395699326529 : Int) * (58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875 : Int) = (516490476869351317062302442354517008067694990483500642493934092300237584100826471354005439550667621963436635412686537107841 : Int) * 3587198490659153069730625 * 16392939169970141972475816001456274219632641878620844391016945725049561083967109587727505340576171875 := rfl
  have hBridge23 : ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH1) = N3.frac (516490476869351317062302442354517008067694990483500642493934092300237584100826471354005439550667621963436635412686537107841) (58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875 + (516490476869351317062302442354517008067694990483500642493934092300237584100826471354005439550667621963436635412686537107841 : Int) * 1) * (58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875 : Int) = (59321217124853554121606394064878884314039190979423383223064845401887588518530009530078857675515826425431987894548886488279716 : Int) * 1 * 58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH1)) = N3.frac (59321217124853554121606394064878884314039190979423383223064845401887588518530009530078857675515826425431987894548886488279716) (58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59321217124853554121606394064878884314039190979423383223064845401887588518530009530078857675515826425431987894548886488279716 : Int) * 58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875 = (59321217124853554121606394064878884314039190979423383223064845401887588518530009530078857675515826425431987894548886488279716 : Int) * 58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082E0LogY ^ 2) * q11EdgeS001G009082E0LogH1)) = q11EdgeS001G009082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082E0LogY ^ 2) 0 5 q11EdgeS001G009082E0LogH1 q11EdgeS001G009082E0LogH0 q11EdgeS001G009082E0LogH1_exact hBridge32
theorem q11EdgeS001G009082E0LogP0_exact : (q11EdgeS001G009082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082E0LogP0 := by
  have hBridge1 : q11EdgeS001G009082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082E0LogP1_exact : (q11EdgeS001G009082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082E0LogP1 := by
  have hBridge1 : q11EdgeS001G009082E0LogP1 = N3.frac (93045227312904859806529) (3587198490659153069730625) := rfl
  have hBridge2 : q11EdgeS001G009082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082E0LogY = N3.frac (-305033157727) (1893990097825) := rfl
  have hInt4 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305033157727 : Int) * (-305033157727 : Int) * (3587198490659153069730625 : Int) = (93045227312904859806529 : Int) * 1893990097825 * 1893990097825 := rfl
  have hBridge8 : (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) = N3.frac (93045227312904859806529) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E0LogY ^ 2) = (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) := pow_two q11EdgeS001G009082E0LogY
  have hBridge10 : (q11EdgeS001G009082E0LogY ^ 2) = N3.frac (93045227312904859806529) (3587198490659153069730625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93045227312904859806529 : Int) * (3587198490659153069730625 : Int) = (93045227312904859806529 : Int) * 1 * 3587198490659153069730625 := rfl
  have hBridge15 : (q11EdgeS001G009082E0LogP0 * (q11EdgeS001G009082E0LogY ^ 2)) = N3.frac (93045227312904859806529) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93045227312904859806529 : Int) * 3587198490659153069730625 = (93045227312904859806529 : Int) * 3587198490659153069730625 := rfl
  have hBridge19 : (q11EdgeS001G009082E0LogP0 * (q11EdgeS001G009082E0LogY ^ 2)) = q11EdgeS001G009082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E0LogY ^ 2) 0 q11EdgeS001G009082E0LogP0 q11EdgeS001G009082E0LogP1 q11EdgeS001G009082E0LogP0_exact hBridge19
theorem q11EdgeS001G009082E0LogP2_exact : (q11EdgeS001G009082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082E0LogP2 := by
  have hBridge1 : q11EdgeS001G009082E0LogP2 = N3.frac (8657414325710136518112785064709567699311027841) (12867993011387305893267608182847806183610062890625) := rfl
  have hBridge2 : q11EdgeS001G009082E0LogP1 = N3.frac (93045227312904859806529) (3587198490659153069730625) := rfl
  have hBridge3 : q11EdgeS001G009082E0LogY = N3.frac (-305033157727) (1893990097825) := rfl
  have hInt4 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305033157727 : Int) * (-305033157727 : Int) * (3587198490659153069730625 : Int) = (93045227312904859806529 : Int) * 1893990097825 * 1893990097825 := rfl
  have hBridge8 : (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) = N3.frac (93045227312904859806529) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E0LogY ^ 2) = (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) := pow_two q11EdgeS001G009082E0LogY
  have hBridge10 : (q11EdgeS001G009082E0LogY ^ 2) = N3.frac (93045227312904859806529) (3587198490659153069730625) := hBridge9.trans hBridge8
  have hInt11 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12867993011387305893267608182847806183610062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93045227312904859806529 : Int) * (93045227312904859806529 : Int) * (12867993011387305893267608182847806183610062890625 : Int) = (8657414325710136518112785064709567699311027841 : Int) * 3587198490659153069730625 * 3587198490659153069730625 := rfl
  have hBridge15 : (q11EdgeS001G009082E0LogP1 * (q11EdgeS001G009082E0LogY ^ 2)) = N3.frac (8657414325710136518112785064709567699311027841) (12867993011387305893267608182847806183610062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12867993011387305893267608182847806183610062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12867993011387305893267608182847806183610062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8657414325710136518112785064709567699311027841 : Int) * 12867993011387305893267608182847806183610062890625 = (8657414325710136518112785064709567699311027841 : Int) * 12867993011387305893267608182847806183610062890625 := rfl
  have hBridge19 : (q11EdgeS001G009082E0LogP1 * (q11EdgeS001G009082E0LogY ^ 2)) = q11EdgeS001G009082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E0LogY ^ 2) 1 q11EdgeS001G009082E0LogP1 q11EdgeS001G009082E0LogP2 q11EdgeS001G009082E0LogP1_exact hBridge19
theorem q11EdgeS001G009082E0LogP3_exact : (q11EdgeS001G009082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082E0LogP3 := by
  have hBridge1 : q11EdgeS001G009082E0LogP3 = N3.frac (805531083877698604402159758719614068241501911428179397690803392573889) (46160045108261073600225837260557274981940971184491964002788582277587890625) := rfl
  have hBridge2 : q11EdgeS001G009082E0LogP2 = N3.frac (8657414325710136518112785064709567699311027841) (12867993011387305893267608182847806183610062890625) := rfl
  have hBridge3 : q11EdgeS001G009082E0LogY = N3.frac (-305033157727) (1893990097825) := rfl
  have hInt4 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305033157727 : Int) * (-305033157727 : Int) * (3587198490659153069730625 : Int) = (93045227312904859806529 : Int) * 1893990097825 * 1893990097825 := rfl
  have hBridge8 : (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) = N3.frac (93045227312904859806529) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E0LogY ^ 2) = (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) := pow_two q11EdgeS001G009082E0LogY
  have hBridge10 : (q11EdgeS001G009082E0LogY ^ 2) = N3.frac (93045227312904859806529) (3587198490659153069730625) := hBridge9.trans hBridge8
  have hInt11 : (12867993011387305893267608182847806183610062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46160045108261073600225837260557274981940971184491964002788582277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8657414325710136518112785064709567699311027841 : Int) * (93045227312904859806529 : Int) * (46160045108261073600225837260557274981940971184491964002788582277587890625 : Int) = (805531083877698604402159758719614068241501911428179397690803392573889 : Int) * 12867993011387305893267608182847806183610062890625 * 3587198490659153069730625 := rfl
  have hBridge15 : (q11EdgeS001G009082E0LogP2 * (q11EdgeS001G009082E0LogY ^ 2)) = N3.frac (805531083877698604402159758719614068241501911428179397690803392573889) (46160045108261073600225837260557274981940971184491964002788582277587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46160045108261073600225837260557274981940971184491964002788582277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46160045108261073600225837260557274981940971184491964002788582277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (805531083877698604402159758719614068241501911428179397690803392573889 : Int) * 46160045108261073600225837260557274981940971184491964002788582277587890625 = (805531083877698604402159758719614068241501911428179397690803392573889 : Int) * 46160045108261073600225837260557274981940971184491964002788582277587890625 := rfl
  have hBridge19 : (q11EdgeS001G009082E0LogP2 * (q11EdgeS001G009082E0LogY ^ 2)) = q11EdgeS001G009082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E0LogY ^ 2) 2 q11EdgeS001G009082E0LogP2 q11EdgeS001G009082E0LogP3 q11EdgeS001G009082E0LogP2_exact hBridge19
theorem q11EdgeS001G009082E0LogP4_exact : (q11EdgeS001G009082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082E0LogP4 := by
  have hBridge1 : q11EdgeS001G009082E0LogP4 = N3.frac (74950822807011097754734788644082676639428404767663994643279335657811478868023354035877121281) (165585244141112545176523393954103779996289311905261054454716623485349101858253632199267730712890625) := rfl
  have hBridge2 : q11EdgeS001G009082E0LogP3 = N3.frac (805531083877698604402159758719614068241501911428179397690803392573889) (46160045108261073600225837260557274981940971184491964002788582277587890625) := rfl
  have hBridge3 : q11EdgeS001G009082E0LogY = N3.frac (-305033157727) (1893990097825) := rfl
  have hInt4 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305033157727 : Int) * (-305033157727 : Int) * (3587198490659153069730625 : Int) = (93045227312904859806529 : Int) * 1893990097825 * 1893990097825 := rfl
  have hBridge8 : (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) = N3.frac (93045227312904859806529) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E0LogY ^ 2) = (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) := pow_two q11EdgeS001G009082E0LogY
  have hBridge10 : (q11EdgeS001G009082E0LogY ^ 2) = N3.frac (93045227312904859806529) (3587198490659153069730625) := hBridge9.trans hBridge8
  have hInt11 : (46160045108261073600225837260557274981940971184491964002788582277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165585244141112545176523393954103779996289311905261054454716623485349101858253632199267730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (805531083877698604402159758719614068241501911428179397690803392573889 : Int) * (93045227312904859806529 : Int) * (165585244141112545176523393954103779996289311905261054454716623485349101858253632199267730712890625 : Int) = (74950822807011097754734788644082676639428404767663994643279335657811478868023354035877121281 : Int) * 46160045108261073600225837260557274981940971184491964002788582277587890625 * 3587198490659153069730625 := rfl
  have hBridge15 : (q11EdgeS001G009082E0LogP3 * (q11EdgeS001G009082E0LogY ^ 2)) = N3.frac (74950822807011097754734788644082676639428404767663994643279335657811478868023354035877121281) (165585244141112545176523393954103779996289311905261054454716623485349101858253632199267730712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165585244141112545176523393954103779996289311905261054454716623485349101858253632199267730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165585244141112545176523393954103779996289311905261054454716623485349101858253632199267730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74950822807011097754734788644082676639428404767663994643279335657811478868023354035877121281 : Int) * 165585244141112545176523393954103779996289311905261054454716623485349101858253632199267730712890625 = (74950822807011097754734788644082676639428404767663994643279335657811478868023354035877121281 : Int) * 165585244141112545176523393954103779996289311905261054454716623485349101858253632199267730712890625 := rfl
  have hBridge19 : (q11EdgeS001G009082E0LogP3 * (q11EdgeS001G009082E0LogY ^ 2)) = q11EdgeS001G009082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E0LogY ^ 2) 3 q11EdgeS001G009082E0LogP3 q11EdgeS001G009082E0LogP4 q11EdgeS001G009082E0LogP3_exact hBridge19
theorem q11EdgeS001G009082E0LogP5_exact : (q11EdgeS001G009082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082E0LogP5 := by
  have hBridge1 : q11EdgeS001G009082E0LogP5 = N3.frac (6973816345367601484920292656282054138783198540381474583053091682781613131751548370108914336948395069959143128643649) (593987137858426290954990824469943104100722181706463460409807184945326777115446293522473254908738977812813649082183837890625) := rfl
  have hBridge2 : q11EdgeS001G009082E0LogP4 = N3.frac (74950822807011097754734788644082676639428404767663994643279335657811478868023354035877121281) (165585244141112545176523393954103779996289311905261054454716623485349101858253632199267730712890625) := rfl
  have hBridge3 : q11EdgeS001G009082E0LogY = N3.frac (-305033157727) (1893990097825) := rfl
  have hInt4 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305033157727 : Int) * (-305033157727 : Int) * (3587198490659153069730625 : Int) = (93045227312904859806529 : Int) * 1893990097825 * 1893990097825 := rfl
  have hBridge8 : (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) = N3.frac (93045227312904859806529) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E0LogY ^ 2) = (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) := pow_two q11EdgeS001G009082E0LogY
  have hBridge10 : (q11EdgeS001G009082E0LogY ^ 2) = N3.frac (93045227312904859806529) (3587198490659153069730625) := hBridge9.trans hBridge8
  have hInt11 : (165585244141112545176523393954103779996289311905261054454716623485349101858253632199267730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (593987137858426290954990824469943104100722181706463460409807184945326777115446293522473254908738977812813649082183837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74950822807011097754734788644082676639428404767663994643279335657811478868023354035877121281 : Int) * (93045227312904859806529 : Int) * (593987137858426290954990824469943104100722181706463460409807184945326777115446293522473254908738977812813649082183837890625 : Int) = (6973816345367601484920292656282054138783198540381474583053091682781613131751548370108914336948395069959143128643649 : Int) * 165585244141112545176523393954103779996289311905261054454716623485349101858253632199267730712890625 * 3587198490659153069730625 := rfl
  have hBridge15 : (q11EdgeS001G009082E0LogP4 * (q11EdgeS001G009082E0LogY ^ 2)) = N3.frac (6973816345367601484920292656282054138783198540381474583053091682781613131751548370108914336948395069959143128643649) (593987137858426290954990824469943104100722181706463460409807184945326777115446293522473254908738977812813649082183837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (593987137858426290954990824469943104100722181706463460409807184945326777115446293522473254908738977812813649082183837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593987137858426290954990824469943104100722181706463460409807184945326777115446293522473254908738977812813649082183837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6973816345367601484920292656282054138783198540381474583053091682781613131751548370108914336948395069959143128643649 : Int) * 593987137858426290954990824469943104100722181706463460409807184945326777115446293522473254908738977812813649082183837890625 = (6973816345367601484920292656282054138783198540381474583053091682781613131751548370108914336948395069959143128643649 : Int) * 593987137858426290954990824469943104100722181706463460409807184945326777115446293522473254908738977812813649082183837890625 := rfl
  have hBridge19 : (q11EdgeS001G009082E0LogP4 * (q11EdgeS001G009082E0LogY ^ 2)) = q11EdgeS001G009082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E0LogY ^ 2) 4 q11EdgeS001G009082E0LogP4 q11EdgeS001G009082E0LogP5 q11EdgeS001G009082E0LogP4_exact hBridge19
theorem q11EdgeS001G009082E0LogP6_exact : (q11EdgeS001G009082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082E0LogP6 := by
  have hBridge1 : q11EdgeS001G009082E0LogP6 = N3.frac (648880327093179904473675476130357761253322542280694982520650714873868941780084092303702272523972117211517974036651467121460599992324584321) (2130749764396697069989933373293516805061216884578661040044016306101796216841973616644117609283999563662640258651936189165752267484724521636962890625) := rfl
  have hBridge2 : q11EdgeS001G009082E0LogP5 = N3.frac (6973816345367601484920292656282054138783198540381474583053091682781613131751548370108914336948395069959143128643649) (593987137858426290954990824469943104100722181706463460409807184945326777115446293522473254908738977812813649082183837890625) := rfl
  have hBridge3 : q11EdgeS001G009082E0LogY = N3.frac (-305033157727) (1893990097825) := rfl
  have hInt4 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305033157727 : Int) * (-305033157727 : Int) * (3587198490659153069730625 : Int) = (93045227312904859806529 : Int) * 1893990097825 * 1893990097825 := rfl
  have hBridge8 : (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) = N3.frac (93045227312904859806529) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E0LogY ^ 2) = (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) := pow_two q11EdgeS001G009082E0LogY
  have hBridge10 : (q11EdgeS001G009082E0LogY ^ 2) = N3.frac (93045227312904859806529) (3587198490659153069730625) := hBridge9.trans hBridge8
  have hInt11 : (593987137858426290954990824469943104100722181706463460409807184945326777115446293522473254908738977812813649082183837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2130749764396697069989933373293516805061216884578661040044016306101796216841973616644117609283999563662640258651936189165752267484724521636962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6973816345367601484920292656282054138783198540381474583053091682781613131751548370108914336948395069959143128643649 : Int) * (93045227312904859806529 : Int) * (2130749764396697069989933373293516805061216884578661040044016306101796216841973616644117609283999563662640258651936189165752267484724521636962890625 : Int) = (648880327093179904473675476130357761253322542280694982520650714873868941780084092303702272523972117211517974036651467121460599992324584321 : Int) * 593987137858426290954990824469943104100722181706463460409807184945326777115446293522473254908738977812813649082183837890625 * 3587198490659153069730625 := rfl
  have hBridge15 : (q11EdgeS001G009082E0LogP5 * (q11EdgeS001G009082E0LogY ^ 2)) = N3.frac (648880327093179904473675476130357761253322542280694982520650714873868941780084092303702272523972117211517974036651467121460599992324584321) (2130749764396697069989933373293516805061216884578661040044016306101796216841973616644117609283999563662640258651936189165752267484724521636962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2130749764396697069989933373293516805061216884578661040044016306101796216841973616644117609283999563662640258651936189165752267484724521636962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2130749764396697069989933373293516805061216884578661040044016306101796216841973616644117609283999563662640258651936189165752267484724521636962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (648880327093179904473675476130357761253322542280694982520650714873868941780084092303702272523972117211517974036651467121460599992324584321 : Int) * 2130749764396697069989933373293516805061216884578661040044016306101796216841973616644117609283999563662640258651936189165752267484724521636962890625 = (648880327093179904473675476130357761253322542280694982520650714873868941780084092303702272523972117211517974036651467121460599992324584321 : Int) * 2130749764396697069989933373293516805061216884578661040044016306101796216841973616644117609283999563662640258651936189165752267484724521636962890625 := rfl
  have hBridge19 : (q11EdgeS001G009082E0LogP5 * (q11EdgeS001G009082E0LogY ^ 2)) = q11EdgeS001G009082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E0LogY ^ 2) 5 q11EdgeS001G009082E0LogP5 q11EdgeS001G009082E0LogP6 q11EdgeS001G009082E0LogP5_exact hBridge19
def q11EdgeS001G009082E0LogPositive : QI := ⟨((482274948821 : Rat) / 274877906944), ((482274948877 : Rat) / 274877906944)⟩
theorem q11EdgeS001G009082E0LogPositive_exact : logPos q11EdgeS001G009082E0LogArgument q11EdgeS001G009082E0LogK = q11EdgeS001G009082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082E0LogArgument q11EdgeS001G009082E0LogK q11EdgeS001G009082E0LogDown q11EdgeS001G009082E0LogUp q11EdgeS001G009082E0LogY q11EdgeS001G009082E0LogH0 q11EdgeS001G009082E0LogP6 q11EdgeS001G009082E0LogPositive
    q11EdgeS001G009082E0LogDown_exact q11EdgeS001G009082E0LogUp_exact q11EdgeS001G009082E0LogY_exact q11EdgeS001G009082E0LogH0_exact q11EdgeS001G009082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082E0LogDown = N3.frac (794478470049) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082E0LogUp = N3.frac (397239235025) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G009082E0LogY = N3.frac (-305033157727) (1893990097825) := rfl
  have hBridge7 : q11EdgeS001G009082E0LogH0 = N3.frac (59321217124853554121606394064878884314039190979423383223064845401887588518530009530078857675515826425431987894548886488279716) (58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875) := rfl
  have hBridge8 : q11EdgeS001G009082E0LogP6 = N3.frac (648880327093179904473675476130357761253322542280694982520650714873868941780084092303702272523972117211517974036651467121460599992324584321) (2130749764396697069989933373293516805061216884578661040044016306101796216841973616644117609283999563662640258651936189165752267484724521636962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (794478470049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794478470048 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1893990097825 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893990097824 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-305033157727 : Int) * 1 < (0 : Int) * 1893990097825 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305033157726 rfl
  have hBridge16 : q11EdgeS001G009082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G009082E0LogY) = N3.frac (305033157727) (1893990097825) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-305033157727) (1893990097825))
  have hInt18 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111375569976587984608833103446670689407283185394753843326819513755594745656682133581929115606154321105473061348602398270518779754638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-305033157727 : Int) * (59321217124853554121606394064878884314039190979423383223064845401887588518530009530078857675515826425431987894548886488279716 : Int) * (111375569976587984608833103446670689407283185394753843326819513755594745656682133581929115606154321105473061348602398270518779754638671875 : Int) = (-18094938179803067626152494139403917390116102742485928466193104611822847492096438659171357344083603668113550167549085135691645747522765532 : Int) * 1893990097825 * 58804726647984202804544091622524367305971495988939882580570911309587350934429183058724852235965158803468551259136199951171875 := rfl
  have hBridge22 : (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogH0) = N3.frac (-18094938179803067626152494139403917390116102742485928466193104611822847492096438659171357344083603668113550167549085135691645747522765532) (111375569976587984608833103446670689407283185394753843326819513755594745656682133581929115606154321105473061348602398270518779754638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (111375569976587984608833103446670689407283185394753843326819513755594745656682133581929115606154321105473061348602398270518779754638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111375569976587984608833103446670689407283185394753843326819513755594745656682133581929115606154321105473061348602398270518779754638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18094938179803067626152494139403917390116102742485928466193104611822847492096438659171357344083603668113550167549085135691645747522765532 : Int) * (111375569976587984608833103446670689407283185394753843326819513755594745656682133581929115606154321105473061348602398270518779754638671875 : Int) = (-36189876359606135252304988278807834780232205484971856932386209223645694984192877318342714688167207336227100335098170271383291495045531064 : Int) * 1 * 111375569976587984608833103446670689407283185394753843326819513755594745656682133581929115606154321105473061348602398270518779754638671875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogH0)) = N3.frac (-36189876359606135252304988278807834780232205484971856932386209223645694984192877318342714688167207336227100335098170271383291495045531064) (111375569976587984608833103446670689407283185394753843326819513755594745656682133581929115606154321105473061348602398270518779754638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2130749764396697069989933373293516805061216884578661040044016306101796216841973616644117609283999563662640258651936189165752267484724521636962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4035618954710295985697124781449420136056175622336679957140482685899636161144744522753861359018607461788661338781963925543700842233108963428367674350738525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305033157727 : Int) * (648880327093179904473675476130357761253322542280694982520650714873868941780084092303702272523972117211517974036651467121460599992324584321 : Int) * (4035618954710295985697124781449420136056175622336679957140482685899636161144744522753861359018607461788661338781963925543700842233108963428367674350738525390625 : Int) = (197930015160161297227305444429883242601323344242311858910399157544796169828730971074998842080853125217931093595417397849386445864074799918567304198367 : Int) * 1893990097825 * 2130749764396697069989933373293516805061216884578661040044016306101796216841973616644117609283999563662640258651936189165752267484724521636962890625 := rfl
  have hBridge32 : ((-q11EdgeS001G009082E0LogY) * q11EdgeS001G009082E0LogP6) = N3.frac (197930015160161297227305444429883242601323344242311858910399157544796169828730971074998842080853125217931093595417397849386445864074799918567304198367) (4035618954710295985697124781449420136056175622336679957140482685899636161144744522753861359018607461788661338781963925543700842233108963428367674350738525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1893990097825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-305033157727 : Int) * (-305033157727 : Int) * (3587198490659153069730625 : Int) = (93045227312904859806529 : Int) * 1893990097825 * 1893990097825 := rfl
  have hBridge37 : (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) = N3.frac (93045227312904859806529) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G009082E0LogY ^ 2) = (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogY) := pow_two q11EdgeS001G009082E0LogY
  have hBridge39 : (q11EdgeS001G009082E0LogY ^ 2) = N3.frac (93045227312904859806529) (3587198490659153069730625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3587198490659153069730625 - (93045227312904859806529 : Int) * 1) * (3587198490659153069730625 : Int) = (3494153263346248209924096 : Int) * 1 * 3587198490659153069730625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G009082E0LogY ^ 2)) = N3.frac (3494153263346248209924096) (3587198490659153069730625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4035618954710295985697124781449420136056175622336679957140482685899636161144744522753861359018607461788661338781963925543700842233108963428367674350738525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3587198490659153069730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3930942538290336684456741892377919330831553201968027844843014324641546171202192975818447442902498867983330460054383651641845354916353146880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3494153263346248209924096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (197930015160161297227305444429883242601323344242311858910399157544796169828730971074998842080853125217931093595417397849386445864074799918567304198367 : Int) * 3587198490659153069730625 * (3930942538290336684456741892377919330831553201968027844843014324641546171202192975818447442902498867983330460054383651641845354916353146880000000000000000000000 : Int) = (197930015160161297227305444429883242601323344242311858910399157544796169828730971074998842080853125217931093595417397849386445864074799918567304198367 : Int) * 4035618954710295985697124781449420136056175622336679957140482685899636161144744522753861359018607461788661338781963925543700842233108963428367674350738525390625 * (3494153263346248209924096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G009082E0LogY) * q11EdgeS001G009082E0LogP6) / ((1 : Rat) - (q11EdgeS001G009082E0LogY ^ 2))) = N3.frac (197930015160161297227305444429883242601323344242311858910399157544796169828730971074998842080853125217931093595417397849386445864074799918567304198367) (3930942538290336684456741892377919330831553201968027844843014324641546171202192975818447442902498867983330460054383651641845354916353146880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3930942538290336684456741892377919330831553201968027844843014324641546171202192975818447442902498867983330460054383651641845354916353146880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (197930015160161297227305444429883242601323344242311858910399157544796169828730971074998842080853125217931093595417397849386445864074799918567304198367 : Int) * (1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 : Int) = (197930015160161297227305444429883242601323344242311858910399157544796169828730971074998842080853125217931093595417397849386445864074799918567304198367 : Int) * 1 * 3930942538290336684456741892377919330831553201968027844843014324641546171202192975818447442902498867983330460054383651641845354916353146880000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G009082E0LogY) * q11EdgeS001G009082E0LogP6) / ((1 : Rat) - (q11EdgeS001G009082E0LogY ^ 2)))) = N3.frac (197930015160161297227305444429883242601323344242311858910399157544796169828730971074998842080853125217931093595417397849386445864074799918567304198367) (1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G009082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G009082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G009082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G009082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((397239235025 : Int) * 1099511627776 - (794478470049 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G009082E0LogUp - q11EdgeS001G009082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794478470049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (794478470049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (794478470049 : Int) = (1 : Int) * 1099511627776 * (794478470049 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G009082E0LogUp - q11EdgeS001G009082E0LogDown) / q11EdgeS001G009082E0LogDown) = N3.frac (1) (794478470049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (111375569976587984608833103446670689407283185394753843326819513755594745656682133581929115606154321105473061348602398270518779754638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (393094253829033668445674189237791933083155320196802784484301432464154617120219297581844744290249886798333046005438365164184535491635314688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-36189876359606135252304988278807834780232205484971856932386209223645694984192877318342714688167207336227100335098170271383291495045531064 : Int) * 1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 - (197930015160161297227305444429883242601323344242311858910399157544796169828730971074998842080853125217931093595417397849386445864074799918567304198367 : Int) * 111375569976587984608833103446670689407283185394753843326819513755594745656682133581929115606154321105473061348602398270518779754638671875) * (393094253829033668445674189237791933083155320196802784484301432464154617120219297581844744290249886798333046005438365164184535491635314688000000000000000000000 : Int) = (-127730277395156729086121943613645034464492289519575200167483973169035199214714026330207856350437206770536866508322100555399321295129691282544377633985642102419 : Int) * 111375569976587984608833103446670689407283185394753843326819513755594745656682133581929115606154321105473061348602398270518779754638671875 * 1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082E0LogY) * q11EdgeS001G009082E0LogP6) / ((1 : Rat) - (q11EdgeS001G009082E0LogY ^ 2))))) = N3.frac (-127730277395156729086121943613645034464492289519575200167483973169035199214714026330207856350437206770536866508322100555399321295129691282544377633985642102419) (393094253829033668445674189237791933083155320196802784484301432464154617120219297581844744290249886798333046005438365164184535491635314688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G009082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (393094253829033668445674189237791933083155320196802784484301432464154617120219297581844744290249886798333046005438365164184535491635314688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (393094253829033668445674189237791933083155320196802784484301432464154617120219297581844744290249886798333046005438365164184535491635314688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-127730277395156729086121943613645034464492289519575200167483973169035199214714026330207856350437206770536866508322100555399321295129691282544377633985642102419 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 393094253829033668445674189237791933083155320196802784484301432464154617120219297581844744290249886798333046005438365164184535491635314688000000000000000000000) * (393094253829033668445674189237791933083155320196802784484301432464154617120219297581844744290249886798333046005438365164184535491635314688000000000000000000000 : Int) = (689686243812573789909429182281011319109299203649999378751645236855000469748577312505232734971467590487992122868742964652688765771526935807705425380903332348269 : Int) * 393094253829033668445674189237791933083155320196802784484301432464154617120219297581844744290249886798333046005438365164184535491635314688000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082E0LogY) * q11EdgeS001G009082E0LogP6) / ((1 : Rat) - (q11EdgeS001G009082E0LogY ^ 2))))) + ((q11EdgeS001G009082E0LogK : Rat) * L2.lo)) = N3.frac (689686243812573789909429182281011319109299203649999378751645236855000469748577312505232734971467590487992122868742964652688765771526935807705425380903332348269) (393094253829033668445674189237791933083155320196802784484301432464154617120219297581844744290249886798333046005438365164184535491635314688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (111375569976587984608833103446670689407283185394753843326819513755594745656682133581929115606154321105473061348602398270518779754638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (655157089715056114076123648729653221805258866994671307473835720773591028533698829303074573817083144663888410009063941940307559152725524480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-36189876359606135252304988278807834780232205484971856932386209223645694984192877318342714688167207336227100335098170271383291495045531064 : Int) * 1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 + (197930015160161297227305444429883242601323344242311858910399157544796169828730971074998842080853125217931093595417397849386445864074799918567304198367 : Int) * 111375569976587984608833103446670689407283185394753843326819513755594745656682133581929115606154321105473061348602398270518779754638671875) * (655157089715056114076123648729653221805258866994671307473835720773591028533698829303074573817083144663888410009063941940307559152725524480000000000000000000000 : Int) = (-212883795526641205036762374537871427820898320798409770784265382674792560327992597331192446534062783230326027368582771862053936925625188228190762777597867371787 : Int) * 111375569976587984608833103446670689407283185394753843326819513755594745656682133581929115606154321105473061348602398270518779754638671875 * 1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082E0LogY) * q11EdgeS001G009082E0LogP6) / ((1 : Rat) - (q11EdgeS001G009082E0LogY ^ 2))))) = N3.frac (-212883795526641205036762374537871427820898320798409770784265382674792560327992597331192446534062783230326027368582771862053936925625188228190762777597867371787) (655157089715056114076123648729653221805258866994671307473835720773591028533698829303074573817083144663888410009063941940307559152725524480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (655157089715056114076123648729653221805258866994671307473835720773591028533698829303074573817083144663888410009063941940307559152725524480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794478470049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-212883795526641205036762374537871427820898320798409770784265382674792560327992597331192446534062783230326027368582771862053936925625188228190762777597867371787 : Int) * 794478470049 + (1 : Int) * 655157089715056114076123648729653221805258866994671307473835720773591028533698829303074573817083144663888410009063941940307559152725524480000000000000000000000) * (1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 : Int) = (-638651386577449701287268173125377085074845211168602442538590487672719026464253048522386000637621005138283722054796095839375553550511210124572288332793602115361 : Int) * 655157089715056114076123648729653221805258866994671307473835720773591028533698829303074573817083144663888410009063941940307559152725524480000000000000000000000 * 794478470049 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082E0LogY) * q11EdgeS001G009082E0LogP6) / ((1 : Rat) - (q11EdgeS001G009082E0LogY ^ 2))))) + ((q11EdgeS001G009082E0LogUp - q11EdgeS001G009082E0LogDown) / q11EdgeS001G009082E0LogDown)) = N3.frac (-638651386577449701287268173125377085074845211168602442538590487672719026464253048522386000637621005138283722054796095839375553550511210124572288332793602115361) (1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G009082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-638651386577449701287268173125377085074845211168602442538590487672719026464253048522386000637621005138283722054796095839375553550511210124572288332793602115361 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000) * (1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 : Int) = (3448431219461202893696383870155340187820797367517837331053302892250411360119468167141779275228706270618088895994882978503039877472853500804139494774025799858399 : Int) * 1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082E0LogY) * q11EdgeS001G009082E0LogP6) / ((1 : Rat) - (q11EdgeS001G009082E0LogY ^ 2))))) + ((q11EdgeS001G009082E0LogUp - q11EdgeS001G009082E0LogDown) / q11EdgeS001G009082E0LogDown)) + ((q11EdgeS001G009082E0LogK : Rat) * L2.hi)) = N3.frac (3448431219461202893696383870155340187820797367517837331053302892250411360119468167141779275228706270618088895994882978503039877472853500804139494774025799858399) (1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (393094253829033668445674189237791933083155320196802784484301432464154617120219297581844744290249886798333046005438365164184535491635314688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1929099795284 : Int) * 393094253829033668445674189237791933083155320196802784484301432464154617120219297581844744290249886798333046005438365164184535491635314688000000000000000000000 ≤ (689686243812573789909429182281011319109299203649999378751645236855000469748577312505232734971467590487992122868742964652688765771526935807705425380903332348269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172633065336314886804278022444986723403615372623136334170009823764437750488912500806346833212339955734067667317830882847655843953935252671527775547964725919744 rfl
  have hInt115 : (689686243812573789909429182281011319109299203649999378751645236855000469748577312505232734971467590487992122868742964652688765771526935807705425380903332348269 : Int) * 1099511627776 < ((1929099795284 : Int)+1) * 393094253829033668445674189237791933083155320196802784484301432464154617120219297581844744290249886798333046005438365164184535491635314688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220461188492718781641396166792805209679539947573666450314291608699716866631306796775497911077909931064265378687607482316528691537700062016472224452035274080255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082E0LogY) * q11EdgeS001G009082E0LogP6) / ((1 : Rat) - (q11EdgeS001G009082E0LogY ^ 2))))) + ((q11EdgeS001G009082E0LogK : Rat) * L2.lo))) = N3.frac (1929099795284) 1099511627776 := root129_rdn_cert (1929099795284 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1929099795508 : Int)-1) * 1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 < (3448431219461202893696383870155340187820797367517837331053302892250411360119468167141779275228706270618088895994882978503039877472853500804139494774025799858399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535875637271933612586524355228702655936239862226026587679315399333933280813589252897533906902393677746683419908691957789399552537573323879352486928674795290623 rfl
  have hInt119 : (3448431219461202893696383870155340187820797367517837331053302892250411360119468167141779275228706270618088895994882978503039877472853500804139494774025799858399 : Int) * 1099511627776 ≤ (1929099795508 : Int) * 1965471269145168342228370946188959665415776600984013922421507162320773085601096487909223721451249433991665230027191825820922677458176573440000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1429595631873234729641846590960257009479536738757987334742191762986839804787507235011689814548855756244981810118499868031523124920603249560647513071325204709376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082E0LogY) * q11EdgeS001G009082E0LogP6) / ((1 : Rat) - (q11EdgeS001G009082E0LogY ^ 2))))) + ((q11EdgeS001G009082E0LogUp - q11EdgeS001G009082E0LogDown) / q11EdgeS001G009082E0LogDown)) + ((q11EdgeS001G009082E0LogK : Rat) * L2.hi))) = N3.frac (1929099795508) 1099511627776 := root129_rup_cert (1929099795508 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G009082E0LogPositive.lo = N3.frac (482274948821) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G009082E0LogPositive.hi = N3.frac (482274948877) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1929099795284 : Int) * 274877906944 = (482274948821 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082E0LogY) * q11EdgeS001G009082E0LogP6) / ((1 : Rat) - (q11EdgeS001G009082E0LogY ^ 2))))) + ((q11EdgeS001G009082E0LogK : Rat) * L2.lo))) = q11EdgeS001G009082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1929099795508 : Int) * 274877906944 = (482274948877 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G009082E0LogY * q11EdgeS001G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082E0LogY) * q11EdgeS001G009082E0LogP6) / ((1 : Rat) - (q11EdgeS001G009082E0LogY ^ 2))))) + ((q11EdgeS001G009082E0LogUp - q11EdgeS001G009082E0LogDown) / q11EdgeS001G009082E0LogDown)) + ((q11EdgeS001G009082E0LogK : Rat) * L2.hi))) = q11EdgeS001G009082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G009082E0LogValue : QI := ⟨((482274948821 : Rat) / 274877906944), ((482274948877 : Rat) / 274877906944)⟩
theorem q11EdgeS001G009082E0LogValue_exact : logI q11EdgeS001G009082E0LogArgument = q11EdgeS001G009082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082E0LogArgument q11EdgeS001G009082E0LogK q11EdgeS001G009082E0LogPositive q11EdgeS001G009082E0LogValue q11EdgeS001G009082E0LogK_exact q11EdgeS001G009082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082E0LogArgument = N3.frac (144932106086106749032842786614676281072351441) (25072192307138922358311448679890686025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25072192307138922358311448679890686025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25072192307138922358311448679890686024999999 rfl
  have hInt7 : (0 : Int) * 25072192307138922358311448679890686025000000 < (144932106086106749032842786614676281072351441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144932106086106749032842786614676281072351440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082E0LogPositive.lo = N3.frac (482274948821) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G009082E0LogPositive.hi = N3.frac (482274948877) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G009082E0LogValue.lo = N3.frac (482274948821) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G009082E0LogValue.hi = N3.frac (482274948877) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (482274948821 : Int) * 274877906944 = (482274948821 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G009082E0LogPositive.lo = q11EdgeS001G009082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (482274948877 : Int) * 274877906944 = (482274948877 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G009082E0LogPositive.hi = q11EdgeS001G009082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082E0AtanMagnitude : Rat := ((12030916453220291240521 : Rat) / 434919971650000000000)
def q11EdgeS001G009082E0AtanReduced : Rat := ((434919971650000000000 : Rat) / 12030916453220291240521)
def q11EdgeS001G009082E0AtanRatio : Rat := ((434919971650000000000 : Rat) / 12030916453220291240521)
def q11EdgeS001G009082E0AtanDown : Rat := ((4968444921 : Rat) / 137438953472)
def q11EdgeS001G009082E0AtanUp : Rat := ((39747559369 : Rat) / 1099511627776)
def q11EdgeS001G009082E0AtanIndex : Nat := 0
theorem q11EdgeS001G009082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082E0AtanArgument = q11EdgeS001G009082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082E0AtanArgument = N3.frac (12030916453220291240521) (434919971650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (0 : Int) * 434919971650000000000 ≤ (12030916453220291240521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030916453220291240521 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082E0AtanMagnitude = N3.frac (12030916453220291240521) (434919971650000000000) := rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12030916453220291240521 : Int) * 434919971650000000000 = (12030916453220291240521 : Int) * 434919971650000000000 := rfl
  have hBridge11 : q11EdgeS001G009082E0AtanArgument = q11EdgeS001G009082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082E0AtanMagnitude = q11EdgeS001G009082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G009082E0AtanMagnitude = N3.frac (12030916453220291240521) (434919971650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (1 : Int) * 434919971650000000000 < (12030916453220291240521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11595996481570291240520 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12030916453220291240521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12030916453220291240521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 434919971650000000000 * (12030916453220291240521 : Int) = (434919971650000000000 : Int) * 1 * (12030916453220291240521 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082E0AtanMagnitude) = N3.frac (434919971650000000000) (12030916453220291240521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082E0AtanReduced = N3.frac (434919971650000000000) (12030916453220291240521) := rfl
  have hInt14 : (12030916453220291240521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12030916453220291240521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (434919971650000000000 : Int) * 12030916453220291240521 = (434919971650000000000 : Int) * 12030916453220291240521 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082E0AtanMagnitude) = q11EdgeS001G009082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082E0AtanIndex_exact : atIdx q11EdgeS001G009082E0AtanReduced = q11EdgeS001G009082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G009082E0AtanReduced = N3.frac (434919971650000000000) (12030916453220291240521) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12030916453220291240521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12030916453220291240520 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (434919971650000000000 : Int) * 8 < (1 : Int) * 12030916453220291240521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8551556680020291240520 rfl
  have hBridge13 : q11EdgeS001G009082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G009082E0AtanIndex]
theorem q11EdgeS001G009082E0AtanRatio_exact : (q11EdgeS001G009082E0AtanReduced - (q11EdgeS001G009082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082E0AtanReduced * ((q11EdgeS001G009082E0AtanIndex : Rat) / 4)) = q11EdgeS001G009082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G009082E0AtanReduced = N3.frac (434919971650000000000) (12030916453220291240521) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G009082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G009082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G009082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12030916453220291240521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12030916453220291240521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((434919971650000000000 : Int) * 1 - (0 : Int) * 12030916453220291240521) * (12030916453220291240521 : Int) = (434919971650000000000 : Int) * 12030916453220291240521 * 1 := rfl
  have hBridge16 : (q11EdgeS001G009082E0AtanReduced - ((q11EdgeS001G009082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (434919971650000000000) (12030916453220291240521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12030916453220291240521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (434919971650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12030916453220291240521 * 1 := rfl
  have hBridge22 : (q11EdgeS001G009082E0AtanReduced * ((q11EdgeS001G009082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082E0AtanReduced * ((q11EdgeS001G009082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12030916453220291240521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12030916453220291240521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (434919971650000000000 : Int) * 1 * (12030916453220291240521 : Int) = (434919971650000000000 : Int) * 12030916453220291240521 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082E0AtanReduced - ((q11EdgeS001G009082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082E0AtanReduced * ((q11EdgeS001G009082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (434919971650000000000) (12030916453220291240521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082E0AtanRatio = N3.frac (434919971650000000000) (12030916453220291240521) := rfl
  have hInt35 : (12030916453220291240521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12030916453220291240521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (434919971650000000000 : Int) * 12030916453220291240521 = (434919971650000000000 : Int) * 12030916453220291240521 := rfl
  have hBridge38 : ((q11EdgeS001G009082E0AtanReduced - ((q11EdgeS001G009082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082E0AtanReduced * ((q11EdgeS001G009082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082E0AtanDown_exact : rdn q11EdgeS001G009082E0AtanRatio = q11EdgeS001G009082E0AtanDown := by
  have hBridge1 : q11EdgeS001G009082E0AtanRatio = N3.frac (434919971650000000000) (12030916453220291240521) := rfl
  have hInt2 : 0 < (12030916453220291240521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39747559368 : Int) * 12030916453220291240521 ≤ (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5361751685541185249272 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 < ((39747559368 : Int)+1) * 12030916453220291240521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6669164767679105991248 rfl
  have hBridge5 : (rdn q11EdgeS001G009082E0AtanRatio) = N3.frac (39747559368) 1099511627776 := root129_rdn_cert (39747559368 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082E0AtanDown = N3.frac (4968444921) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39747559368 : Int) * 137438953472 = (4968444921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082E0AtanRatio) = q11EdgeS001G009082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082E0AtanUp_exact : rup q11EdgeS001G009082E0AtanRatio = q11EdgeS001G009082E0AtanUp := by
  have hBridge1 : q11EdgeS001G009082E0AtanRatio = N3.frac (434919971650000000000) (12030916453220291240521) := rfl
  have hInt2 : 0 < (12030916453220291240521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39747559369 : Int)-1) * 12030916453220291240521 < (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5361751685541185249271 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 ≤ (39747559369 : Int) * 12030916453220291240521 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6669164767679105991249 rfl
  have hBridge5 : (rup q11EdgeS001G009082E0AtanRatio) = N3.frac (39747559369) 1099511627776 := root129_rup_cert (39747559369 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082E0AtanUp = N3.frac (39747559369) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39747559369 : Int) * 1099511627776 = (39747559369 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082E0AtanRatio) = q11EdgeS001G009082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082E0AtanH0 : Rat := ((84135128642386463545799028142512427656606070699191997641155764123299714020029573764586240507539114576568867226183 : Rat) / (35 * 2 ^ 370))
def q11EdgeS001G009082E0AtanH1 : Rat := ((4452525485419833732685293168276452963145463696594761595536413773199091247183261399521557531 : Rat) / (105 * 2 ^ 296))
def q11EdgeS001G009082E0AtanH2 : Rat := ((47135911078064916693877528749476186222990396467232904045189061293223 : Rat) / (35 * 2 ^ 222))
def q11EdgeS001G009082E0AtanH3 : Rat := ((356449637169550817377847847285915910952454741 : Rat) / (7 * 2 ^ 148))
def q11EdgeS001G009082E0AtanH4 : Rat := ((18869268749260663012405 : Rat) / (9 * 2 ^ 74))
def q11EdgeS001G009082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082E0AtanP1 : Rat := ((24685444933010696241 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G009082E0AtanP2 : Rat := ((609371191540703457425391308115571530081 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G009082E0AtanP3 : Rat := ((15042598992541148607480383617953932230587987938511485125521 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G009082E0AtanP4 : Rat := ((371333249079736700950617219006639528794943721653429492744792650461263487866561 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G009082E0AtanP5 : Rat := ((9166526471953785127379020004119913780321895886709930611377943995795542933017867653016134312297201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G009082E0AtanP6 : Rat := ((226279784450399979059106086357792226449151907516230742707402417873881434430913411567549140896467144965025233125521441 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G009082E0AtanH6_exact : hsum (-q11EdgeS001G009082E0AtanDown ^ 2) 6 0 = q11EdgeS001G009082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G009082E0AtanDown = N3.frac (4968444921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4968444921 : Int) * (4968444921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24685444933010696241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E0AtanDown ^ 2) = (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) := pow_two q11EdgeS001G009082E0AtanDown
  have hBridge8 : (q11EdgeS001G009082E0AtanDown ^ 2) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082E0AtanDown ^ 2)) = N3.frac (-24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082E0AtanH5_exact : hsum (-q11EdgeS001G009082E0AtanDown ^ 2) 5 1 = q11EdgeS001G009082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G009082E0AtanDown = N3.frac (4968444921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4968444921 : Int) * (4968444921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24685444933010696241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E0AtanDown ^ 2) = (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) := pow_two q11EdgeS001G009082E0AtanDown
  have hBridge8 : (q11EdgeS001G009082E0AtanDown ^ 2) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082E0AtanDown ^ 2)) = N3.frac (-24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-24685444933010696241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH6)) = q11EdgeS001G009082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082E0AtanDown ^ 2) 5 0 q11EdgeS001G009082E0AtanH6 q11EdgeS001G009082E0AtanH5 q11EdgeS001G009082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f5c86642f97671b9 : q11EdgeS001G009082E0AtanH4 = N3.frac (18869268749260663012405) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E0AtanH4_exact : hsum (-q11EdgeS001G009082E0AtanDown ^ 2) 4 2 = q11EdgeS001G009082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G009082E0AtanDown = N3.frac (4968444921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4968444921 : Int) * (4968444921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24685444933010696241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E0AtanDown ^ 2) = (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) := pow_two q11EdgeS001G009082E0AtanDown
  have hBridge8 : (q11EdgeS001G009082E0AtanDown ^ 2) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082E0AtanDown ^ 2)) = N3.frac (-24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082E0AtanH4 = N3.frac (18869268749260663012405) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f5c86642f97671b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-24685444933010696241 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-2244131357546426931 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH5) = N3.frac (-2244131357546426931) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-2244131357546426931 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18869268749260663012405 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH5)) = N3.frac (18869268749260663012405) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18869268749260663012405 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18869268749260663012405 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH5)) = q11EdgeS001G009082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082E0AtanDown ^ 2) 4 1 q11EdgeS001G009082E0AtanH5 q11EdgeS001G009082E0AtanH4 q11EdgeS001G009082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_77b0ea487663801d : q11EdgeS001G009082E0AtanH3 = N3.frac (356449637169550817377847847285915910952454741) (((7 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E0AtanH3_exact : hsum (-q11EdgeS001G009082E0AtanDown ^ 2) 3 3 = q11EdgeS001G009082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G009082E0AtanDown = N3.frac (4968444921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4968444921 : Int) * (4968444921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24685444933010696241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E0AtanDown ^ 2) = (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) := pow_two q11EdgeS001G009082E0AtanDown
  have hBridge8 : (q11EdgeS001G009082E0AtanDown ^ 2) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082E0AtanDown ^ 2)) = N3.frac (-24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082E0AtanH3 = N3.frac (356449637169550817377847847285915910952454741) (((7 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_77b0ea487663801d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082E0AtanH4 = N3.frac (18869268749260663012405) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f5c86642f97671b9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-24685444933010696241 : Int) * (18869268749260663012405 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (-51755143848450412389092153779696163318845 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH4) = N3.frac (-51755143848450412389092153779696163318845) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 148 : Nat) : Int) + (-51755143848450412389092153779696163318845 : Int) * 7) * (((7 * 2 ^ 148 : Nat) : Int) : Int) = (356449637169550817377847847285915910952454741 : Int) * 7 * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH4)) = N3.frac (356449637169550817377847847285915910952454741) (((7 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (356449637169550817377847847285915910952454741 : Int) * ((7 * 2 ^ 148 : Nat) : Int) = (356449637169550817377847847285915910952454741 : Int) * ((7 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH4)) = q11EdgeS001G009082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082E0AtanDown ^ 2) 3 2 q11EdgeS001G009082E0AtanH4 q11EdgeS001G009082E0AtanH3 q11EdgeS001G009082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_afa09901e200f151 : q11EdgeS001G009082E0AtanH2 = N3.frac (47135911078064916693877528749476186222990396467232904045189061293223) (((35 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E0AtanH2_exact : hsum (-q11EdgeS001G009082E0AtanDown ^ 2) 2 4 = q11EdgeS001G009082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G009082E0AtanDown = N3.frac (4968444921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4968444921 : Int) * (4968444921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24685444933010696241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E0AtanDown ^ 2) = (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) := pow_two q11EdgeS001G009082E0AtanDown
  have hBridge8 : (q11EdgeS001G009082E0AtanDown ^ 2) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082E0AtanDown ^ 2)) = N3.frac (-24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082E0AtanH2 = N3.frac (47135911078064916693877528749476186222990396467232904045189061293223) (((35 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_afa09901e200f151
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082E0AtanH3 = N3.frac (356449637169550817377847847285915910952454741) (((7 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_77b0ea487663801d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-24685444933010696241 : Int) * (356449637169550817377847847285915910952454741 : Int) * (((7 * 2 ^ 222 : Nat) : Int) : Int) = (-8799117889740589357949530561633491174921254442619559348451328581 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((7 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH3) = N3.frac (-8799117889740589357949530561633491174921254442619559348451328581) (((7 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 222 : Nat) : Int) + (-8799117889740589357949530561633491174921254442619559348451328581 : Int) * 5) * (((35 * 2 ^ 222 : Nat) : Int) : Int) = (47135911078064916693877528749476186222990396467232904045189061293223 : Int) * 5 * ((7 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH3)) = N3.frac (47135911078064916693877528749476186222990396467232904045189061293223) (((35 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (47135911078064916693877528749476186222990396467232904045189061293223 : Int) * ((35 * 2 ^ 222 : Nat) : Int) = (47135911078064916693877528749476186222990396467232904045189061293223 : Int) * ((35 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH3)) = q11EdgeS001G009082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082E0AtanDown ^ 2) 2 3 q11EdgeS001G009082E0AtanH3 q11EdgeS001G009082E0AtanH2 q11EdgeS001G009082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7264ff57e4c58c81 : q11EdgeS001G009082E0AtanH1 = N3.frac (4452525485419833732685293168276452963145463696594761595536413773199091247183261399521557531) (((105 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E0AtanH1_exact : hsum (-q11EdgeS001G009082E0AtanDown ^ 2) 1 5 = q11EdgeS001G009082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G009082E0AtanDown = N3.frac (4968444921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4968444921 : Int) * (4968444921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24685444933010696241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E0AtanDown ^ 2) = (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) := pow_two q11EdgeS001G009082E0AtanDown
  have hBridge8 : (q11EdgeS001G009082E0AtanDown ^ 2) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082E0AtanDown ^ 2)) = N3.frac (-24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082E0AtanH1 = N3.frac (4452525485419833732685293168276452963145463696594761595536413773199091247183261399521557531) (((105 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7264ff57e4c58c81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082E0AtanH2 = N3.frac (47135911078064916693877528749476186222990396467232904045189061293223) (((35 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_afa09901e200f151
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-24685444933010696241 : Int) * (47135911078064916693877528749476186222990396467232904045189061293223 : Int) * (((35 * 2 ^ 296 : Nat) : Int) : Int) = (-1163570937284860342310591706353921384874471516491317576714486587872615349679215084874743 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((35 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH2) = N3.frac (-1163570937284860342310591706353921384874471516491317576714486587872615349679215084874743) (((35 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 296 : Nat) : Int) + (-1163570937284860342310591706353921384874471516491317576714486587872615349679215084874743 : Int) * 3) * (((105 * 2 ^ 296 : Nat) : Int) : Int) = (4452525485419833732685293168276452963145463696594761595536413773199091247183261399521557531 : Int) * 3 * ((35 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH2)) = N3.frac (4452525485419833732685293168276452963145463696594761595536413773199091247183261399521557531) (((105 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (4452525485419833732685293168276452963145463696594761595536413773199091247183261399521557531 : Int) * ((105 * 2 ^ 296 : Nat) : Int) = (4452525485419833732685293168276452963145463696594761595536413773199091247183261399521557531 : Int) * ((105 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH2)) = q11EdgeS001G009082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082E0AtanDown ^ 2) 1 4 q11EdgeS001G009082E0AtanH2 q11EdgeS001G009082E0AtanH1 q11EdgeS001G009082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d85dd3ae57c72b75 : q11EdgeS001G009082E0AtanH0 = N3.frac (84135128642386463545799028142512427656606070699191997641155764123299714020029573764586240507539114576568867226183) (((35 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E0AtanH0_exact : hsum (-q11EdgeS001G009082E0AtanDown ^ 2) 0 6 = q11EdgeS001G009082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G009082E0AtanDown = N3.frac (4968444921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4968444921 : Int) * (4968444921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24685444933010696241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E0AtanDown ^ 2) = (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) := pow_two q11EdgeS001G009082E0AtanDown
  have hBridge8 : (q11EdgeS001G009082E0AtanDown ^ 2) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082E0AtanDown ^ 2)) = N3.frac (-24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082E0AtanH0 = N3.frac (84135128642386463545799028142512427656606070699191997641155764123299714020029573764586240507539114576568867226183) (((35 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d85dd3ae57c72b75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082E0AtanH1 = N3.frac (4452525485419833732685293168276452963145463696594761595536413773199091247183261399521557531) (((105 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7264ff57e4c58c81
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-24685444933010696241 : Int) * (4452525485419833732685293168276452963145463696594761595536413773199091247183261399521557531 : Int) * (((35 * 2 ^ 370 : Nat) : Int) : Int) = (-36637524227719341759956446417411404538391853682186524993544296414657440077992849152731594570995740095682313657 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((105 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH1) = N3.frac (-36637524227719341759956446417411404538391853682186524993544296414657440077992849152731594570995740095682313657) (((35 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 370 : Nat) : Int) + (-36637524227719341759956446417411404538391853682186524993544296414657440077992849152731594570995740095682313657 : Int) * 1) * (((35 * 2 ^ 370 : Nat) : Int) : Int) = (84135128642386463545799028142512427656606070699191997641155764123299714020029573764586240507539114576568867226183 : Int) * 1 * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH1)) = N3.frac (84135128642386463545799028142512427656606070699191997641155764123299714020029573764586240507539114576568867226183) (((35 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (84135128642386463545799028142512427656606070699191997641155764123299714020029573764586240507539114576568867226183 : Int) * ((35 * 2 ^ 370 : Nat) : Int) = (84135128642386463545799028142512427656606070699191997641155764123299714020029573764586240507539114576568867226183 : Int) * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082E0AtanDown ^ 2)) * q11EdgeS001G009082E0AtanH1)) = q11EdgeS001G009082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082E0AtanDown ^ 2) 0 5 q11EdgeS001G009082E0AtanH1 q11EdgeS001G009082E0AtanH0 q11EdgeS001G009082E0AtanH1_exact hBridge33
theorem q11EdgeS001G009082E0AtanP0_exact : (q11EdgeS001G009082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G009082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9fdeb46e3e4650ad : q11EdgeS001G009082E0AtanP1 = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E0AtanP1_exact : (q11EdgeS001G009082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G009082E0AtanP1 = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9fdeb46e3e4650ad
  have hBridge2 : q11EdgeS001G009082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082E0AtanDown = N3.frac (4968444921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4968444921 : Int) * (4968444921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24685444933010696241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E0AtanDown ^ 2) = (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) := pow_two q11EdgeS001G009082E0AtanDown
  have hBridge10 : (q11EdgeS001G009082E0AtanDown ^ 2) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (24685444933010696241 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24685444933010696241 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082E0AtanP0 * (q11EdgeS001G009082E0AtanDown ^ 2)) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24685444933010696241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (24685444933010696241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082E0AtanP0 * (q11EdgeS001G009082E0AtanDown ^ 2)) = q11EdgeS001G009082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E0AtanDown ^ 2) 0 q11EdgeS001G009082E0AtanP0 q11EdgeS001G009082E0AtanP1 q11EdgeS001G009082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_795da522e734beab : q11EdgeS001G009082E0AtanP2 = N3.frac (609371191540703457425391308115571530081) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E0AtanP2_exact : (q11EdgeS001G009082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G009082E0AtanP2 = N3.frac (609371191540703457425391308115571530081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_795da522e734beab
  have hBridge2 : q11EdgeS001G009082E0AtanP1 = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9fdeb46e3e4650ad
  have hBridge3 : q11EdgeS001G009082E0AtanDown = N3.frac (4968444921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4968444921 : Int) * (4968444921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24685444933010696241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E0AtanDown ^ 2) = (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) := pow_two q11EdgeS001G009082E0AtanDown
  have hBridge10 : (q11EdgeS001G009082E0AtanDown ^ 2) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24685444933010696241 : Int) * (24685444933010696241 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (609371191540703457425391308115571530081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082E0AtanP1 * (q11EdgeS001G009082E0AtanDown ^ 2)) = N3.frac (609371191540703457425391308115571530081) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (609371191540703457425391308115571530081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (609371191540703457425391308115571530081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082E0AtanP1 * (q11EdgeS001G009082E0AtanDown ^ 2)) = q11EdgeS001G009082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E0AtanDown ^ 2) 1 q11EdgeS001G009082E0AtanP1 q11EdgeS001G009082E0AtanP2 q11EdgeS001G009082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_05323bf81f1bcec5 : q11EdgeS001G009082E0AtanP3 = N3.frac (15042598992541148607480383617953932230587987938511485125521) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E0AtanP3_exact : (q11EdgeS001G009082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G009082E0AtanP3 = N3.frac (15042598992541148607480383617953932230587987938511485125521) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_05323bf81f1bcec5
  have hBridge2 : q11EdgeS001G009082E0AtanP2 = N3.frac (609371191540703457425391308115571530081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_795da522e734beab
  have hBridge3 : q11EdgeS001G009082E0AtanDown = N3.frac (4968444921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4968444921 : Int) * (4968444921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24685444933010696241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E0AtanDown ^ 2) = (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) := pow_two q11EdgeS001G009082E0AtanDown
  have hBridge10 : (q11EdgeS001G009082E0AtanDown ^ 2) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (609371191540703457425391308115571530081 : Int) * (24685444933010696241 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (15042598992541148607480383617953932230587987938511485125521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082E0AtanP2 * (q11EdgeS001G009082E0AtanDown ^ 2)) = N3.frac (15042598992541148607480383617953932230587987938511485125521) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15042598992541148607480383617953932230587987938511485125521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (15042598992541148607480383617953932230587987938511485125521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082E0AtanP2 * (q11EdgeS001G009082E0AtanDown ^ 2)) = q11EdgeS001G009082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E0AtanDown ^ 2) 2 q11EdgeS001G009082E0AtanP2 q11EdgeS001G009082E0AtanP3 q11EdgeS001G009082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2225563ac8f330fa : q11EdgeS001G009082E0AtanP4 = N3.frac (371333249079736700950617219006639528794943721653429492744792650461263487866561) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E0AtanP4_exact : (q11EdgeS001G009082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G009082E0AtanP4 = N3.frac (371333249079736700950617219006639528794943721653429492744792650461263487866561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2225563ac8f330fa
  have hBridge2 : q11EdgeS001G009082E0AtanP3 = N3.frac (15042598992541148607480383617953932230587987938511485125521) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_05323bf81f1bcec5
  have hBridge3 : q11EdgeS001G009082E0AtanDown = N3.frac (4968444921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4968444921 : Int) * (4968444921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24685444933010696241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E0AtanDown ^ 2) = (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) := pow_two q11EdgeS001G009082E0AtanDown
  have hBridge10 : (q11EdgeS001G009082E0AtanDown ^ 2) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15042598992541148607480383617953932230587987938511485125521 : Int) * (24685444933010696241 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (371333249079736700950617219006639528794943721653429492744792650461263487866561 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082E0AtanP3 * (q11EdgeS001G009082E0AtanDown ^ 2)) = N3.frac (371333249079736700950617219006639528794943721653429492744792650461263487866561) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (371333249079736700950617219006639528794943721653429492744792650461263487866561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (371333249079736700950617219006639528794943721653429492744792650461263487866561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082E0AtanP3 * (q11EdgeS001G009082E0AtanDown ^ 2)) = q11EdgeS001G009082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E0AtanDown ^ 2) 3 q11EdgeS001G009082E0AtanP3 q11EdgeS001G009082E0AtanP4 q11EdgeS001G009082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cd35659cbe566de2 : q11EdgeS001G009082E0AtanP5 = N3.frac (9166526471953785127379020004119913780321895886709930611377943995795542933017867653016134312297201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E0AtanP5_exact : (q11EdgeS001G009082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G009082E0AtanP5 = N3.frac (9166526471953785127379020004119913780321895886709930611377943995795542933017867653016134312297201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cd35659cbe566de2
  have hBridge2 : q11EdgeS001G009082E0AtanP4 = N3.frac (371333249079736700950617219006639528794943721653429492744792650461263487866561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2225563ac8f330fa
  have hBridge3 : q11EdgeS001G009082E0AtanDown = N3.frac (4968444921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4968444921 : Int) * (4968444921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24685444933010696241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E0AtanDown ^ 2) = (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) := pow_two q11EdgeS001G009082E0AtanDown
  have hBridge10 : (q11EdgeS001G009082E0AtanDown ^ 2) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (371333249079736700950617219006639528794943721653429492744792650461263487866561 : Int) * (24685444933010696241 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (9166526471953785127379020004119913780321895886709930611377943995795542933017867653016134312297201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082E0AtanP4 * (q11EdgeS001G009082E0AtanDown ^ 2)) = N3.frac (9166526471953785127379020004119913780321895886709930611377943995795542933017867653016134312297201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9166526471953785127379020004119913780321895886709930611377943995795542933017867653016134312297201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (9166526471953785127379020004119913780321895886709930611377943995795542933017867653016134312297201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082E0AtanP4 * (q11EdgeS001G009082E0AtanDown ^ 2)) = q11EdgeS001G009082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E0AtanDown ^ 2) 4 q11EdgeS001G009082E0AtanP4 q11EdgeS001G009082E0AtanP5 q11EdgeS001G009082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d53fff112c26afbc : q11EdgeS001G009082E0AtanP6 = N3.frac (226279784450399979059106086357792226449151907516230742707402417873881434430913411567549140896467144965025233125521441) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E0AtanP6_exact : (q11EdgeS001G009082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G009082E0AtanP6 = N3.frac (226279784450399979059106086357792226449151907516230742707402417873881434430913411567549140896467144965025233125521441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d53fff112c26afbc
  have hBridge2 : q11EdgeS001G009082E0AtanP5 = N3.frac (9166526471953785127379020004119913780321895886709930611377943995795542933017867653016134312297201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cd35659cbe566de2
  have hBridge3 : q11EdgeS001G009082E0AtanDown = N3.frac (4968444921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4968444921 : Int) * (4968444921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24685444933010696241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E0AtanDown ^ 2) = (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanDown) := pow_two q11EdgeS001G009082E0AtanDown
  have hBridge10 : (q11EdgeS001G009082E0AtanDown ^ 2) = N3.frac (24685444933010696241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9166526471953785127379020004119913780321895886709930611377943995795542933017867653016134312297201 : Int) * (24685444933010696241 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (226279784450399979059106086357792226449151907516230742707402417873881434430913411567549140896467144965025233125521441 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082E0AtanP5 * (q11EdgeS001G009082E0AtanDown ^ 2)) = N3.frac (226279784450399979059106086357792226449151907516230742707402417873881434430913411567549140896467144965025233125521441) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226279784450399979059106086357792226449151907516230742707402417873881434430913411567549140896467144965025233125521441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (226279784450399979059106086357792226449151907516230742707402417873881434430913411567549140896467144965025233125521441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082E0AtanP5 * (q11EdgeS001G009082E0AtanDown ^ 2)) = q11EdgeS001G009082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E0AtanDown ^ 2) 5 q11EdgeS001G009082E0AtanP5 q11EdgeS001G009082E0AtanP6 q11EdgeS001G009082E0AtanP5_exact hBridge19
def q11EdgeS001G009082E0AtanSeries : QI := ⟨((102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621 : Rat) / (455 * 2 ^ 481)), ((102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051 : Rat) / (455 * 2 ^ 481))⟩
def q11EdgeS001G009082E0AtanShifted : QI := ⟨((102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621 : Rat) / (455 * 2 ^ 481)), ((102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051 : Rat) / (455 * 2 ^ 481))⟩
def q11EdgeS001G009082E0AtanPositive : QI := ⟨((83153799019450507669010462609243641383264360306760519546716017378664611234325943017500280032864671262934103581329767835312684718000908186565554858658189410776961 : Rat) / (8678436279296875 * 2 ^ 481)), ((83153799019499787542299029222004506266541656336104855647383861552906363163334707020089762221929005023742695931693322820777524859147170709154562917575058797414527 : Rat) / (8678436279296875 * 2 ^ 481))⟩
def q11EdgeS001G009082E0AtanValue : QI := ⟨((1687378567767 : Rat) / 1099511627776), ((1687378567769 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dfc32cbbeab5bf91 : q11EdgeS001G009082E0AtanSeries.lo = N3.frac (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34b2367d3d08a38f : q11EdgeS001G009082E0AtanSeries.hi = N3.frac (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E0AtanSeries_exact : atser q11EdgeS001G009082E0AtanRatio = q11EdgeS001G009082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082E0AtanRatio q11EdgeS001G009082E0AtanDown q11EdgeS001G009082E0AtanUp q11EdgeS001G009082E0AtanH0 q11EdgeS001G009082E0AtanP6 q11EdgeS001G009082E0AtanSeries
    q11EdgeS001G009082E0AtanDown_exact q11EdgeS001G009082E0AtanUp_exact q11EdgeS001G009082E0AtanH0_exact q11EdgeS001G009082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082E0AtanDown = N3.frac (4968444921) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G009082E0AtanUp = N3.frac (39747559369) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G009082E0AtanH0 = N3.frac (84135128642386463545799028142512427656606070699191997641155764123299714020029573764586240507539114576568867226183) (((35 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d85dd3ae57c72b75
  have hBridge7 : q11EdgeS001G009082E0AtanP6 = N3.frac (226279784450399979059106086357792226449151907516230742707402417873881434430913411567549140896467144965025233125521441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d53fff112c26afbc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4968444921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4968444921 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G009082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (4968444921 : Int) * (84135128642386463545799028142512427656606070699191997641155764123299714020029573764586240507539114576568867226183 : Int) * (((35 * 2 ^ 407 : Nat) : Int) : Int) = (418020752580946650123276832261401935369844364063167399484044336828282481883568428040453356316167176026790653976652284566543 : Int) * 137438953472 * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanH0) = N3.frac (418020752580946650123276832261401935369844364063167399484044336828282481883568428040453356316167176026790653976652284566543) (((35 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4968444921 : Int) * (226279784450399979059106086357792226449151907516230742707402417873881434430913411567549140896467144965025233125521441 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1124258645777564552374721993564560176274570659656478358668651332188605831454466265093572177504965573244850342159337959013051161 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanP6) = N3.frac (1124258645777564552374721993564560176274570659656478358668651332188605831454466265093572177504965573244850342159337959013051161) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1124258645777564552374721993564560176274570659656478358668651332188605831454466265093572177504965573244850342159337959013051161 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1124258645777564552374721993564560176274570659656478358668651332188605831454466265093572177504965573244850342159337959013051161 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanP6) / (13 : Rat)) = N3.frac (1124258645777564552374721993564560176274570659656478358668651332188605831454466265093572177504965573244850342159337959013051161) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((418020752580946650123276832261401935369844364063167399484044336828282481883568428040453356316167176026790653976652284566543 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1124258645777564552374721993564560176274570659656478358668651332188605831454466265093572177504965573244850342159337959013051161 : Int) * ((35 * 2 ^ 407 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621 : Int) * ((35 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanH0) - ((q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanP6) / (13 : Rat))) = N3.frac (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((418020752580946650123276832261401935369844364063167399484044336828282481883568428040453356316167176026790653976652284566543 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1124258645777564552374721993564560176274570659656478358668651332188605831454466265093572177504965573244850342159337959013051161 : Int) * ((35 * 2 ^ 407 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (102650453938874774391507168837881045080838508608899299894253507400326271968344313459790863276506104945192821394969257280195958336527590843739382891 : Int) * ((35 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanH0) + ((q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanP6) / (13 : Rat))) = N3.frac (102650453938874774391507168837881045080838508608899299894253507400326271968344313459790863276506104945192821394969257280195958336527590843739382891) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39747559369 : Int) * 137438953472 - (4968444921 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G009082E0AtanUp - q11EdgeS001G009082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((102650453938874774391507168837881045080838508608899299894253507400326271968344313459790863276506104945192821394969257280195958336527590843739382891 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 481 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051 : Int) * ((455 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanH0) + ((q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G009082E0AtanUp - q11EdgeS001G009082E0AtanDown)) = N3.frac (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G009082E0AtanSeries.lo = N3.frac (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dfc32cbbeab5bf91
  have hBridge52 : q11EdgeS001G009082E0AtanSeries.hi = N3.frac (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34b2367d3d08a38f
  have hInt53 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanH0) - ((q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanP6) / (13 : Rat))) = q11EdgeS001G009082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanH0) + ((q11EdgeS001G009082E0AtanDown * q11EdgeS001G009082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G009082E0AtanUp - q11EdgeS001G009082E0AtanDown)) = q11EdgeS001G009082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5734e0dc5d5a9fe7 : q11EdgeS001G009082E0AtanShifted.lo = N3.frac (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8aa7f138423bcc68 : q11EdgeS001G009082E0AtanShifted.hi = N3.frac (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E0AtanShifted_exact : atanS q11EdgeS001G009082E0AtanReduced = q11EdgeS001G009082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082E0AtanReduced q11EdgeS001G009082E0AtanRatio q11EdgeS001G009082E0AtanIndex q11EdgeS001G009082E0AtanSeries q11EdgeS001G009082E0AtanShifted
    q11EdgeS001G009082E0AtanIndex_exact q11EdgeS001G009082E0AtanRatio_exact q11EdgeS001G009082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082E0AtanSeries.lo = N3.frac (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dfc32cbbeab5bf91
  have hBridge5 : q11EdgeS001G009082E0AtanSeries.hi = N3.frac (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34b2367d3d08a38f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 481 : Nat) : Int) + (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621 : Int) * 1) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621 : Int) * 1 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G009082E0AtanSeries.lo) = N3.frac (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 481 : Nat) : Int) + (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051 : Int) * 1) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051 : Int) * 1 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G009082E0AtanSeries.hi) = N3.frac (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G009082E0AtanShifted.lo = N3.frac (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5734e0dc5d5a9fe7
  have hBridge17 : q11EdgeS001G009082E0AtanShifted.hi = N3.frac (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8aa7f138423bcc68
  have hInt18 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G009082E0AtanSeries.lo) = q11EdgeS001G009082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G009082E0AtanSeries.hi) = q11EdgeS001G009082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G009082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_80eed715de92cd3d : q11EdgeS001G009082E0AtanPositive.lo = N3.frac (83153799019450507669010462609243641383264360306760519546716017378664611234325943017500280032864671262934103581329767835312684718000908186565554858658189410776961) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fdca98d6880407d : q11EdgeS001G009082E0AtanPositive.hi = N3.frac (83153799019499787542299029222004506266541656336104855647383861552906363163334707020089762221929005023742695931693322820777524859147170709154562917575058797414527) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G009082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E0AtanPositive_exact : atanP q11EdgeS001G009082E0AtanMagnitude = q11EdgeS001G009082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082E0AtanMagnitude q11EdgeS001G009082E0AtanReduced q11EdgeS001G009082E0AtanShifted q11EdgeS001G009082E0AtanPositive
    q11EdgeS001G009082E0AtanReduced_exact q11EdgeS001G009082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082E0AtanMagnitude = N3.frac (12030916453220291240521) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (1 : Int) * 434919971650000000000 < (12030916453220291240521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11595996481570291240520 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082E0AtanShifted.lo = N3.frac (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5734e0dc5d5a9fe7
  have hBridge24 : q11EdgeS001G009082E0AtanShifted.hi = N3.frac (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8aa7f138423bcc68
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 481 : Nat) : Int) - (102650453941458458919276708956630594554190399727109509418571708317733131660744242179256457457079674695776902819423530306218232640900702122966099051 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) = (83153799019450507669010462609243641383264360306760519546716017378664611234325943017500280032864671262934103581329767835312684718000908186565554858658189410776961 : Int) * 100000000000000000000 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082E0AtanShifted.hi) = N3.frac (83153799019450507669010462609243641383264360306760519546716017378664611234325943017500280032864671262934103581329767835312684718000908186565554858658189410776961) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 481 : Nat) : Int) - (102650453938874774312809063633451526414607969059380087555033561224372786861538720206588455074693466388642768969621667153056434385373933712825801621 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) = (83153799019499787542299029222004506266541656336104855647383861552906363163334707020089762221929005023742695931693322820777524859147170709154562917575058797414527 : Int) * 200000000000000000000 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082E0AtanShifted.lo) = N3.frac (83153799019499787542299029222004506266541656336104855647383861552906363163334707020089762221929005023742695931693322820777524859147170709154562917575058797414527) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082E0AtanPositive.lo = N3.frac (83153799019450507669010462609243641383264360306760519546716017378664611234325943017500280032864671262934103581329767835312684718000908186565554858658189410776961) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_80eed715de92cd3d
  have hBridge46 : q11EdgeS001G009082E0AtanPositive.hi = N3.frac (83153799019499787542299029222004506266541656336104855647383861552906363163334707020089762221929005023742695931693322820777524859147170709154562917575058797414527) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0fdca98d6880407d
  have hInt47 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (83153799019450507669010462609243641383264360306760519546716017378664611234325943017500280032864671262934103581329767835312684718000908186565554858658189410776961 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) = (83153799019450507669010462609243641383264360306760519546716017378664611234325943017500280032864671262934103581329767835312684718000908186565554858658189410776961 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082E0AtanShifted.hi) = q11EdgeS001G009082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (83153799019499787542299029222004506266541656336104855647383861552906363163334707020089762221929005023742695931693322820777524859147170709154562917575058797414527 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) = (83153799019499787542299029222004506266541656336104855647383861552906363163334707020089762221929005023742695931693322820777524859147170709154562917575058797414527 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082E0AtanShifted.lo) = q11EdgeS001G009082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082E0AtanValue_exact : atanI q11EdgeS001G009082E0AtanArgument = q11EdgeS001G009082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082E0AtanArgument q11EdgeS001G009082E0AtanMagnitude q11EdgeS001G009082E0AtanPositive q11EdgeS001G009082E0AtanValue
    q11EdgeS001G009082E0AtanMagnitude_exact q11EdgeS001G009082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082E0AtanArgument = N3.frac (12030916453220291240521) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (0 : Int) * 434919971650000000000 ≤ (12030916453220291240521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030916453220291240521 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082E0AtanPositive.lo = N3.frac (83153799019450507669010462609243641383264360306760519546716017378664611234325943017500280032864671262934103581329767835312684718000908186565554858658189410776961) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_80eed715de92cd3d
  have hBridge10 : q11EdgeS001G009082E0AtanPositive.hi = N3.frac (83153799019499787542299029222004506266541656336104855647383861552906363163334707020089762221929005023742695931693322820777524859147170709154562917575058797414527) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0fdca98d6880407d
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1687378567767 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) ≤ (83153799019450507669010462609243641383264360306760519546716017378664611234325943017500280032864671262934103581329767835312684718000908186565554858658189410776961 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30249988457053001644556576534960360811296583093738318009304809104649417676052632111940653655714202641776931104304910373203094554524209195117046236302705988468736 rfl
  have hInt13 : (83153799019450507669010462609243641383264360306760519546716017378664611234325943017500280032864671262934103581329767835312684718000908186565554858658189410776961 : Int) * 1099511627776 < ((1687378567767 : Int)+1) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23933803290756464346601975236428290812071190149691318894111497071709535462794465557841575840054872632794344746381735646443696100004453288646153763697294011531263 rfl
  have hBridge14 : (rdn q11EdgeS001G009082E0AtanPositive.lo) = N3.frac (1687378567767) 1099511627776 := root129_rdn_cert (1687378567767 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1687378567769 : Int)-1) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) < (83153799019499787542299029222004506266541656336104855647383861552906363163334707020089762221929005023742695931693322820777524859147170709154562917575058797414527 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30249990405350434219903226005387707996141257901650629827155736934704567194200175237243823891552336482659702708144667960909004610459767416223017004155601999101951 rfl
  have hInt17 : (83153799019499787542299029222004506266541656336104855647383861552906363163334707020089762221929005023742695931693322820777524859147170709154562917575058797414527 : Int) * 1099511627776 ≤ (1687378567769 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23933801342459031771255325766000943627226515341779007076260569241654385944646922432538405604216738791911573142541978058737786044068895067540182995844398000898048 rfl
  have hBridge18 : (rup q11EdgeS001G009082E0AtanPositive.hi) = N3.frac (1687378567769) 1099511627776 := root129_rup_cert (1687378567769 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082E0AtanValue.lo = N3.frac (1687378567767) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G009082E0AtanValue.hi = N3.frac (1687378567769) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687378567767 : Int) * 1099511627776 = (1687378567767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082E0AtanPositive.lo) = q11EdgeS001G009082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687378567769 : Int) * 1099511627776 = (1687378567769 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082E0AtanPositive.hi) = q11EdgeS001G009082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082E0 : EV := ⟨⟨((-88855664653 : Rat) / 549755813888), ((-44427832259 : Rat) / 274877906944)⟩, ⟨((482274948821 : Rat) / 549755813888), ((482274948877 : Rat) / 549755813888)⟩, ⟨((1687378567767 : Rat) / 1099511627776), ((1687378567769 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G009082E0AtU_exact : edge q11EdgeS001G009082E0U q11EdgeS001G009082Y = q11EdgeS001G009082E0 := by
  refine q11Edge082_exact q11EdgeS001G009082E0U q11EdgeS001G009082Y q11EdgeS001G009082E0LogArgument q11EdgeS001G009082E0AtanArgument q11EdgeS001G009082E0LogValue q11EdgeS001G009082E0AtanValue q11EdgeS001G009082E0
    q11EdgeS001G009082E0LogArgument_exact q11EdgeS001G009082E0AtanArgument_exact q11EdgeS001G009082E0LogValue_exact q11EdgeS001G009082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082E0U = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge5 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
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
  have hInt17 : 0 < (5007214026496063645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007214026496063644999 rfl
  have hInt18 : (0 : Int) * 5007214026496063645000 ≤ (12030916453220291240521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030916453220291240521 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082E0LogValue.lo = N3.frac (482274948821) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G009082E0LogValue.hi = N3.frac (482274948877) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (482274948821 : Int) * (549755813888 : Int) = (482274948821 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E0LogValue.lo) = N3.frac (482274948821) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (482274948877 : Int) * (549755813888 : Int) = (482274948877 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E0LogValue.hi) = N3.frac (482274948877) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082E0AtanValue.lo = N3.frac (1687378567767) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G009082E0AtanValue.hi = N3.frac (1687378567769) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((482274948821 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67480865067 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E0LogValue.lo) - (1 : Rat)) = N3.frac (-67480865067) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2752745022447753065985222901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12030916453220291240521 : Int) * (-67480865067 : Int) * (2752745022447753065985222901760000 : Int) = (-811856649812108690828039643779907 : Int) * 5007214026496063645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E0LogValue.lo) - (1 : Rat))) = N3.frac (-811856649812108690828039643779907) (2752745022447753065985222901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (1687378567767 : Int) * (8602328195149228331203821568 : Int) = (1146679123212564443446171875 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082E0AtanValue.lo) = N3.frac (1146679123212564443446171875) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2752745022447753065985222901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2752745022447753065985222901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-811856649812108690828039643779907 : Int) * 8602328195149228331203821568 + (1146679123212564443446171875 : Int) * 2752745022447753065985222901760000) * (2752745022447753065985222901760000 : Int) = (-444919330384088068925264643779907 : Int) * 2752745022447753065985222901760000 * 8602328195149228331203821568 := rfl
  have hBridge57 : ((q11EdgeS001G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082E0AtanValue.lo)) = N3.frac (-444919330384088068925264643779907) (2752745022447753065985222901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((482274948877 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67480865011 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E0LogValue.hi) - (1 : Rat)) = N3.frac (-67480865011) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2752745022447753065985222901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12030916453220291240521 : Int) * (-67480865011 : Int) * (2752745022447753065985222901760000 : Int) = (-811856649138377369447703334310731 : Int) * 5007214026496063645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E0LogValue.hi) - (1 : Rat))) = N3.frac (-811856649138377369447703334310731) (2752745022447753065985222901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (1687378567769 : Int) * (8602328195149228331203821568 : Int) = (1146679123213923568357578125 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082E0AtanValue.hi) = N3.frac (1146679123213923568357578125) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2752745022447753065985222901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2752745022447753065985222901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-811856649138377369447703334310731 : Int) * 8602328195149228331203821568 + (1146679123213923568357578125 : Int) * 2752745022447753065985222901760000) * (2752745022447753065985222901760000 : Int) = (-444919329709921827573278334310731 : Int) * 2752745022447753065985222901760000 * 8602328195149228331203821568 := rfl
  have hBridge77 : ((q11EdgeS001G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082E0AtanValue.hi)) = N3.frac (-444919329709921827573278334310731) (2752745022447753065985222901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2752745022447753065985222901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-177711329306 : Int) * 2752745022447753065985222901760000 ≤ (-444919330384088068925264643779907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48399335712883050457907926663168 rfl
  have hInt80 : (-444919330384088068925264643779907 : Int) * 1099511627776 < ((-177711329306 : Int)+1) * 2752745022447753065985222901760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2704345686734870015527314975096831 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082E0AtanValue.lo))) = N3.frac (-177711329306) 1099511627776 := root129_rdn_cert (-177711329306 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2752745022447753065985222901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-177711329036 : Int)-1) * 2752745022447753065985222901760000 < (-444919329709921827573278334310731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 813609717817458395753533610655743 rfl
  have hInt84 : (-444919329709921827573278334310731 : Int) * 1099511627776 ≤ (-177711329036 : Int) * 2752745022447753065985222901760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1939135304630294670231689291104256 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082E0AtanValue.hi))) = N3.frac (-177711329036) 1099511627776 := root129_rup_cert (-177711329036 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082E0.g.lo = N3.frac (-88855664653) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-177711329306 : Int) * 549755813888 = (-88855664653 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082E0AtanValue.lo))) = q11EdgeS001G009082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082E0.g.hi = N3.frac (-44427832259) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-177711329036 : Int) * 274877906944 = (-44427832259 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082E0AtanValue.hi))) = q11EdgeS001G009082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082E0.l.lo = N3.frac (482274948821) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (482274948821 : Int) * 549755813888 = (482274948821 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E0LogValue.lo) = q11EdgeS001G009082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082E0.l.hi = N3.frac (482274948877) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (482274948877 : Int) * 549755813888 = (482274948877 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E0LogValue.hi) = q11EdgeS001G009082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082E0.a.lo = N3.frac (1687378567767) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687378567767 : Int) * 1099511627776 = (1687378567767 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G009082E0AtanValue.lo = q11EdgeS001G009082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082E0.a.hi = N3.frac (1687378567769) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687378567769 : Int) * 1099511627776 = (1687378567769 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G009082E0AtanValue.hi = q11EdgeS001G009082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082E0_exact : edge (q11EdgeS001G009082X) q11EdgeS001G009082Y = q11EdgeS001G009082E0 := by
  rw [q11EdgeS001G009082E0U_exact]
  exact q11EdgeS001G009082E0AtU_exact

end Li2Lean.P0.Q11Data
end
