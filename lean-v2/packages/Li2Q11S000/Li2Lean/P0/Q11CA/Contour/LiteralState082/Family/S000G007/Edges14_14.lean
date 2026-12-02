/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G007.Coordinates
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
def q11EdgeS000G007082E0U : Rat := ((12031975148544318484169 : Rat) / 5000165455763525405000)
def q11EdgeS000G007082E0LogArgument : Rat := ((144772764308035592734335661476232037903620561 : Rat) / 25001654585010863733774739594080414025000000)
def q11EdgeS000G007082E0AtanArgument : Rat := ((12031975148544318484169 : Rat) / 65866021950000000000)
theorem q11EdgeS000G007082E0U_exact : q11EdgeS000G007082X = q11EdgeS000G007082E0U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : q11EdgeS000G007082E0U = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031975148544318484169 : Int) * 5000165455763525405000 = (12031975148544318484169 : Int) * 5000165455763525405000 := rfl
  have hBridge6 : q11EdgeS000G007082X = q11EdgeS000G007082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G007082E0LogArgument_exact : q11EdgeS000G007082E0U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082E0LogArgument := by
  have hBridge1 : q11EdgeS000G007082E0U = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hInt2 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031975148544318484169 : Int) * (12031975148544318484169 : Int) * (25001654585010863733774739594080414025000000 : Int) = (144768425975188074852533161476232037903620561 : Int) * 5000165455763525405000 * 5000165455763525405000 := rfl
  have hBridge6 : (q11EdgeS000G007082E0U * q11EdgeS000G007082E0U) = N3.frac (144768425975188074852533161476232037903620561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E0U ^ 2) = (q11EdgeS000G007082E0U * q11EdgeS000G007082E0U) := pow_two q11EdgeS000G007082E0U
  have hBridge8 : (q11EdgeS000G007082E0U ^ 2) = N3.frac (144768425975188074852533161476232037903620561) (25001654585010863733774739594080414025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt10 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13173204390000000 : Int) * (13173204390000000 : Int) * (1000066183400434549350989583763216561 : Int) = (173533313900715272100000000000000 : Int) * 1000033091152705081 * 1000033091152705081 := rfl
  have hBridge14 : (q11EdgeS000G007082Y * q11EdgeS000G007082Y) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G007082Y ^ 2) = (q11EdgeS000G007082Y * q11EdgeS000G007082Y) := pow_two q11EdgeS000G007082Y
  have hBridge16 : (q11EdgeS000G007082Y ^ 2) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := hBridge15.trans hBridge14
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144768425975188074852533161476232037903620561 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 25001654585010863733774739594080414025000000) * (25001654585010863733774739594080414025000000 : Int) = (144772764308035592734335661476232037903620561 : Int) * 25001654585010863733774739594080414025000000 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082E0U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (144772764308035592734335661476232037903620561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082E0LogArgument = N3.frac (144772764308035592734335661476232037903620561) (25001654585010863733774739594080414025000000) := rfl
  have hInt23 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144772764308035592734335661476232037903620561 : Int) * 25001654585010863733774739594080414025000000 = (144772764308035592734335661476232037903620561 : Int) * 25001654585010863733774739594080414025000000 := rfl
  have hBridge26 : ((q11EdgeS000G007082E0U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082E0AtanArgument_exact : q11EdgeS000G007082E0U / q11EdgeS000G007082Y = q11EdgeS000G007082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G007082E0U = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031975148544318484169 : Int) * 1000033091152705081 * (65866021950000000000 : Int) = (12031975148544318484169 : Int) * 5000165455763525405000 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082E0U / q11EdgeS000G007082Y) = N3.frac (12031975148544318484169) (65866021950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082E0AtanArgument = N3.frac (12031975148544318484169) (65866021950000000000) := rfl
  have hInt10 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031975148544318484169 : Int) * 65866021950000000000 = (12031975148544318484169 : Int) * 65866021950000000000 := rfl
  have hBridge13 : (q11EdgeS000G007082E0U / q11EdgeS000G007082Y) = q11EdgeS000G007082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082E0LogK : Int := 3
def q11EdgeS000G007082E0LogDown : Rat := ((397922008523 : Rat) / 549755813888)
def q11EdgeS000G007082E0LogUp : Rat := ((795844017047 : Rat) / 1099511627776)
def q11EdgeS000G007082E0LogY : Rat := ((-151833805365 : Rat) / 947677822411)
theorem q11EdgeS000G007082E0LogK_exact : logRed q11EdgeS000G007082E0LogArgument = q11EdgeS000G007082E0LogK := by
  have hBridge1 : q11EdgeS000G007082E0LogArgument = N3.frac (144772764308035592734335661476232037903620561) (25001654585010863733774739594080414025000000) := rfl
  have hInt2 : (25001654585010863733774739594080414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5869720670810141781169130066247313302162959 : Int) * 144772764308035592734335661476232037903620561 + (33988777996263641519877526559523809553512181 : Int) * 25001654585010863733774739594080414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082E0LogArgument.num = (144772764308035592734335661476232037903620561 : Int) ∧ q11EdgeS000G007082E0LogArgument.den = (25001654585010863733774739594080414025000000 : Nat) := N3.canonical hInt2 (-5869720670810141781169130066247313302162959) (33988777996263641519877526559523809553512181) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144772764308035592734335661476232037903620561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144772764308035592734335661476232037903620561 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144772764308035592734335661476232037903620561 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001654585010863733774739594080414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001654585010863733774739594080414025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001654585010863733774739594080414025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100006618340043454935098958376321656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144772764308035592734335661476232037903620561 : Int) * 1 * (100006618340043454935098958376321656100000000 : Int) = (144772764308035592734335661476232037903620561 : Int) * 25001654585010863733774739594080414025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G007082E0LogArgument / pow2z (2 : Int)) = N3.frac (144772764308035592734335661476232037903620561) (100006618340043454935098958376321656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100006618340043454935098958376321656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100006618340043454935098958376321656099999999 rfl
  have hInt41 : (4 : Int) * 100006618340043454935098958376321656100000000 < (144772764308035592734335661476232037903620561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34291819563932958462611150923409489310861682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G007082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G007082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144772764308035592734335661476232037903620561 : Int) - (Nat.log2 25001654585010863733774739594080414025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G007082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G007082E0LogDown_exact : rdn (q11EdgeS000G007082E0LogArgument / pow2z q11EdgeS000G007082E0LogK) = q11EdgeS000G007082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G007082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G007082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E0LogArgument = N3.frac (144772764308035592734335661476232037903620561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200013236680086909870197916752643312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144772764308035592734335661476232037903620561 : Int) * 1 * (200013236680086909870197916752643312200000000 : Int) = (144772764308035592734335661476232037903620561 : Int) * 25001654585010863733774739594080414025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082E0LogArgument / pow2z q11EdgeS000G007082E0LogK) = N3.frac (144772764308035592734335661476232037903620561) (200013236680086909870197916752643312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200013236680086909870197916752643312200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795844017046 : Int) * 200013236680086909870197916752643312200000000 ≤ (144772764308035592734335661476232037903620561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106689696775145368213230010436873867772302336 rfl
  have hInt18 : (144772764308035592734335661476232037903620561 : Int) * 1099511627776 < ((795844017046 : Int)+1) * 200013236680086909870197916752643312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93323539904941541656967906315769444427697663 rfl
  have hBridge19 : (rdn (q11EdgeS000G007082E0LogArgument / pow2z q11EdgeS000G007082E0LogK)) = N3.frac (795844017046) 1099511627776 := root129_rdn_cert (795844017046 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082E0LogDown = N3.frac (397922008523) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795844017046 : Int) * 549755813888 = (397922008523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G007082E0LogArgument / pow2z q11EdgeS000G007082E0LogK)) = q11EdgeS000G007082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082E0LogUp_exact : rup (q11EdgeS000G007082E0LogArgument / pow2z q11EdgeS000G007082E0LogK) = q11EdgeS000G007082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G007082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G007082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E0LogArgument = N3.frac (144772764308035592734335661476232037903620561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200013236680086909870197916752643312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144772764308035592734335661476232037903620561 : Int) * 1 * (200013236680086909870197916752643312200000000 : Int) = (144772764308035592734335661476232037903620561 : Int) * 25001654585010863733774739594080414025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082E0LogArgument / pow2z q11EdgeS000G007082E0LogK) = N3.frac (144772764308035592734335661476232037903620561) (200013236680086909870197916752643312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200013236680086909870197916752643312200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795844017047 : Int)-1) * 200013236680086909870197916752643312200000000 < (144772764308035592734335661476232037903620561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106689696775145368213230010436873867772302335 rfl
  have hInt18 : (144772764308035592734335661476232037903620561 : Int) * 1099511627776 ≤ (795844017047 : Int) * 200013236680086909870197916752643312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93323539904941541656967906315769444427697664 rfl
  have hBridge19 : (rup (q11EdgeS000G007082E0LogArgument / pow2z q11EdgeS000G007082E0LogK)) = N3.frac (795844017047) 1099511627776 := root129_rup_cert (795844017047 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082E0LogUp = N3.frac (795844017047) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795844017047 : Int) * 1099511627776 = (795844017047 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G007082E0LogArgument / pow2z q11EdgeS000G007082E0LogK)) = q11EdgeS000G007082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082E0LogY_exact : logCoordinate q11EdgeS000G007082E0LogDown = q11EdgeS000G007082E0LogY := by
  have hBridge1 : q11EdgeS000G007082E0LogDown = N3.frac (397922008523) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((397922008523 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-151833805365 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082E0LogDown - (1 : Rat)) = N3.frac (-151833805365) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((397922008523 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (947677822411 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082E0LogDown + (1 : Rat)) = N3.frac (947677822411) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-151833805365 : Int) * 549755813888 * (947677822411 : Int) = (-151833805365 : Int) * 549755813888 * (947677822411 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082E0LogDown - (1 : Rat)) / (q11EdgeS000G007082E0LogDown + (1 : Rat))) = N3.frac (-151833805365) (947677822411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082E0LogDown = ((q11EdgeS000G007082E0LogDown - (1 : Rat)) / (q11EdgeS000G007082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082E0LogDown = N3.frac (-151833805365) (947677822411) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082E0LogY = N3.frac (-151833805365) (947677822411) := rfl
  have hInt23 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-151833805365 : Int) * 947677822411 = (-151833805365 : Int) * 947677822411 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082E0LogDown = q11EdgeS000G007082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082E0LogH0 : Rat := ((4125373129480080929284021433056232164683647926586303996772427007888987538568724115473664614804286120796948940721361543732 : Rat) / 4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207)
def q11EdgeS000G007082E0LogH1 : Rat := ((4625352782468210758162258812089611026672369494693898489434040413448536608729364807067277988791687 : Rat) / 13661709101973464498984426042686239126867090261912618406576135667658814807836442933305334053523701)
def q11EdgeS000G007082E0LogH2 : Rat := ((5165501599912956449986403327350319914860681814699305460830168277609080352 : Rat) / 25353174674140870810633541206603114467240192089118075990529821872467908635)
def q11EdgeS000G007082E0LogH3 : Rat := ((823012963464038120385486621298250837172818455541 : Rat) / 5646000463862723048382733519805690364350901625687)
def q11EdgeS000G007082E0LogH4 : Rat := ((916955213277341247039196 : Rat) / 8082839295806893684676289)
def q11EdgeS000G007082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082E0LogP1 : Rat := ((23053504451616702783225 : Rat) / 898093255089654853852921)
def q11EdgeS000G007082E0LogP2 : Rat := ((531464067500711132117423573591787461341400625 : Rat) / 806571494837531864054676217115098623478700232241)
def q11EdgeS000G007082E0LogP3 : Rat := ((12252109246001963899546041233294154102430250676423580732357254515625 : Rat) / 724376419261167737446672605902946127635434059689087885443709196356225961)
def q11EdgeS000G007082E0LogP4 : Rat := ((282454055044400438585312145791842328935258810256067566503340667824765989221680636750390625 : Rat) / 650557576284450690427829811556487577469861441043458019360768365126610228944592520633587335882081)
def q11EdgeS000G007082E0LogP5 : Rat := ((6511555815343274715431914797663570731514421208829958153262121635273818191663295977162975249622227993043447265625 : Rat) / 584261371308538770878019949404968101011482151642667289553856565831273966702826792720950423473070958216144541496973408601)
def q11EdgeS000G007082E0LogP6 : Rat := ((150114180975966812339572537851182523973231222105766833567082465427365397810716416916628435390762221982027725707605116663934453369140625 : Rat) / 524721196781631061888114398541762871499592303775475044257911953644605490819155918248813526250558712821417927180012157026252855626171647290373521)
theorem q11EdgeS000G007082E0LogH6_exact : hsum (q11EdgeS000G007082E0LogY ^ 2) 6 0 = q11EdgeS000G007082E0LogH6 := by
  have hBridge1 : q11EdgeS000G007082E0LogY = N3.frac (-151833805365) (947677822411) := rfl
  have hInt2 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151833805365 : Int) * (-151833805365 : Int) * (898093255089654853852921 : Int) = (23053504451616702783225 : Int) * 947677822411 * 947677822411 := rfl
  have hBridge6 : (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) = N3.frac (23053504451616702783225) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E0LogY ^ 2) = (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) := pow_two q11EdgeS000G007082E0LogY
  have hBridge8 : (q11EdgeS000G007082E0LogY ^ 2) = N3.frac (23053504451616702783225) (898093255089654853852921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082E0LogH5_exact : hsum (q11EdgeS000G007082E0LogY ^ 2) 5 1 = q11EdgeS000G007082E0LogH5 := by
  have hBridge1 : q11EdgeS000G007082E0LogY = N3.frac (-151833805365) (947677822411) := rfl
  have hInt2 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151833805365 : Int) * (-151833805365 : Int) * (898093255089654853852921 : Int) = (23053504451616702783225 : Int) * 947677822411 * 947677822411 := rfl
  have hBridge6 : (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) = N3.frac (23053504451616702783225) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E0LogY ^ 2) = (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) := pow_two q11EdgeS000G007082E0LogY
  have hBridge8 : (q11EdgeS000G007082E0LogY ^ 2) = N3.frac (23053504451616702783225) (898093255089654853852921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23053504451616702783225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 898093255089654853852921 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH6)) = q11EdgeS000G007082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082E0LogY ^ 2) 5 0 q11EdgeS000G007082E0LogH6 q11EdgeS000G007082E0LogH5 q11EdgeS000G007082E0LogH6_exact hBridge32
theorem q11EdgeS000G007082E0LogH4_exact : hsum (q11EdgeS000G007082E0LogY ^ 2) 4 2 = q11EdgeS000G007082E0LogH4 := by
  have hBridge1 : q11EdgeS000G007082E0LogY = N3.frac (-151833805365) (947677822411) := rfl
  have hInt2 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151833805365 : Int) * (-151833805365 : Int) * (898093255089654853852921 : Int) = (23053504451616702783225 : Int) * 947677822411 * 947677822411 := rfl
  have hBridge6 : (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) = N3.frac (23053504451616702783225) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E0LogY ^ 2) = (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) := pow_two q11EdgeS000G007082E0LogY
  have hBridge8 : (q11EdgeS000G007082E0LogY ^ 2) = N3.frac (23053504451616702783225) (898093255089654853852921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E0LogH4 = N3.frac (916955213277341247039196) (8082839295806893684676289) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23053504451616702783225 : Int) * (1 : Int) * (898093255089654853852921 : Int) = (2095773131965154798475 : Int) * 898093255089654853852921 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH5) = N3.frac (2095773131965154798475) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8082839295806893684676289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 898093255089654853852921 + (2095773131965154798475 : Int) * 9) * (8082839295806893684676289 : Int) = (916955213277341247039196 : Int) * 9 * 898093255089654853852921 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH5)) = N3.frac (916955213277341247039196) (8082839295806893684676289) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8082839295806893684676289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8082839295806893684676289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (916955213277341247039196 : Int) * 8082839295806893684676289 = (916955213277341247039196 : Int) * 8082839295806893684676289 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH5)) = q11EdgeS000G007082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082E0LogY ^ 2) 4 1 q11EdgeS000G007082E0LogH5 q11EdgeS000G007082E0LogH4 q11EdgeS000G007082E0LogH5_exact hBridge32
theorem q11EdgeS000G007082E0LogH3_exact : hsum (q11EdgeS000G007082E0LogY ^ 2) 3 3 = q11EdgeS000G007082E0LogH3 := by
  have hBridge1 : q11EdgeS000G007082E0LogY = N3.frac (-151833805365) (947677822411) := rfl
  have hInt2 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151833805365 : Int) * (-151833805365 : Int) * (898093255089654853852921 : Int) = (23053504451616702783225 : Int) * 947677822411 * 947677822411 := rfl
  have hBridge6 : (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) = N3.frac (23053504451616702783225) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E0LogY ^ 2) = (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) := pow_two q11EdgeS000G007082E0LogY
  have hBridge8 : (q11EdgeS000G007082E0LogY ^ 2) = N3.frac (23053504451616702783225) (898093255089654853852921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E0LogH3 = N3.frac (823012963464038120385486621298250837172818455541) (5646000463862723048382733519805690364350901625687) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082E0LogH4 = N3.frac (916955213277341247039196) (8082839295806893684676289) := rfl
  have hInt19 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8082839295806893684676289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (806571494837531864054676217115098623478700232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23053504451616702783225 : Int) * (916955213277341247039196 : Int) * (806571494837531864054676217115098623478700232241 : Int) = (2348781232358036618687200597593173384874031900 : Int) * 898093255089654853852921 * 8082839295806893684676289 := rfl
  have hBridge23 : ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH4) = N3.frac (2348781232358036618687200597593173384874031900) (806571494837531864054676217115098623478700232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (806571494837531864054676217115098623478700232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5646000463862723048382733519805690364350901625687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 806571494837531864054676217115098623478700232241 + (2348781232358036618687200597593173384874031900 : Int) * 7) * (5646000463862723048382733519805690364350901625687 : Int) = (823012963464038120385486621298250837172818455541 : Int) * 7 * 806571494837531864054676217115098623478700232241 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH4)) = N3.frac (823012963464038120385486621298250837172818455541) (5646000463862723048382733519805690364350901625687) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5646000463862723048382733519805690364350901625687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5646000463862723048382733519805690364350901625687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (823012963464038120385486621298250837172818455541 : Int) * 5646000463862723048382733519805690364350901625687 = (823012963464038120385486621298250837172818455541 : Int) * 5646000463862723048382733519805690364350901625687 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH4)) = q11EdgeS000G007082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082E0LogY ^ 2) 3 2 q11EdgeS000G007082E0LogH4 q11EdgeS000G007082E0LogH3 q11EdgeS000G007082E0LogH4_exact hBridge32
theorem q11EdgeS000G007082E0LogH2_exact : hsum (q11EdgeS000G007082E0LogY ^ 2) 2 4 = q11EdgeS000G007082E0LogH2 := by
  have hBridge1 : q11EdgeS000G007082E0LogY = N3.frac (-151833805365) (947677822411) := rfl
  have hInt2 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151833805365 : Int) * (-151833805365 : Int) * (898093255089654853852921 : Int) = (23053504451616702783225 : Int) * 947677822411 * 947677822411 := rfl
  have hBridge6 : (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) = N3.frac (23053504451616702783225) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E0LogY ^ 2) = (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) := pow_two q11EdgeS000G007082E0LogY
  have hBridge8 : (q11EdgeS000G007082E0LogY ^ 2) = N3.frac (23053504451616702783225) (898093255089654853852921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E0LogH2 = N3.frac (5165501599912956449986403327350319914860681814699305460830168277609080352) (25353174674140870810633541206603114467240192089118075990529821872467908635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082E0LogH3 = N3.frac (823012963464038120385486621298250837172818455541) (5646000463862723048382733519805690364350901625687) := rfl
  have hInt19 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5646000463862723048382733519805690364350901625687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5070634934828174162126708241320622893448038417823615198105964374493581727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23053504451616702783225 : Int) * (823012963464038120385486621298250837172818455541 : Int) * (5070634934828174162126708241320622893448038417823615198105964374493581727 : Int) = (18973333016956457571939017205939404282528679375138052544840780623099725 : Int) * 898093255089654853852921 * 5646000463862723048382733519805690364350901625687 := rfl
  have hBridge23 : ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH3) = N3.frac (18973333016956457571939017205939404282528679375138052544840780623099725) (5070634934828174162126708241320622893448038417823615198105964374493581727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5070634934828174162126708241320622893448038417823615198105964374493581727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25353174674140870810633541206603114467240192089118075990529821872467908635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5070634934828174162126708241320622893448038417823615198105964374493581727 + (18973333016956457571939017205939404282528679375138052544840780623099725 : Int) * 5) * (25353174674140870810633541206603114467240192089118075990529821872467908635 : Int) = (5165501599912956449986403327350319914860681814699305460830168277609080352 : Int) * 5 * 5070634934828174162126708241320622893448038417823615198105964374493581727 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH3)) = N3.frac (5165501599912956449986403327350319914860681814699305460830168277609080352) (25353174674140870810633541206603114467240192089118075990529821872467908635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25353174674140870810633541206603114467240192089118075990529821872467908635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25353174674140870810633541206603114467240192089118075990529821872467908635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5165501599912956449986403327350319914860681814699305460830168277609080352 : Int) * 25353174674140870810633541206603114467240192089118075990529821872467908635 = (5165501599912956449986403327350319914860681814699305460830168277609080352 : Int) * 25353174674140870810633541206603114467240192089118075990529821872467908635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH3)) = q11EdgeS000G007082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082E0LogY ^ 2) 2 3 q11EdgeS000G007082E0LogH3 q11EdgeS000G007082E0LogH2 q11EdgeS000G007082E0LogH3_exact hBridge32
theorem q11EdgeS000G007082E0LogH1_exact : hsum (q11EdgeS000G007082E0LogY ^ 2) 1 5 = q11EdgeS000G007082E0LogH1 := by
  have hBridge1 : q11EdgeS000G007082E0LogY = N3.frac (-151833805365) (947677822411) := rfl
  have hInt2 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151833805365 : Int) * (-151833805365 : Int) * (898093255089654853852921 : Int) = (23053504451616702783225 : Int) * 947677822411 * 947677822411 := rfl
  have hBridge6 : (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) = N3.frac (23053504451616702783225) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E0LogY ^ 2) = (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) := pow_two q11EdgeS000G007082E0LogY
  have hBridge8 : (q11EdgeS000G007082E0LogY ^ 2) = N3.frac (23053504451616702783225) (898093255089654853852921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E0LogH1 = N3.frac (4625352782468210758162258812089611026672369494693898489434040413448536608729364807067277988791687) (13661709101973464498984426042686239126867090261912618406576135667658814807836442933305334053523701) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082E0LogH2 = N3.frac (5165501599912956449986403327350319914860681814699305460830168277609080352) (25353174674140870810633541206603114467240192089118075990529821872467908635) := rfl
  have hInt19 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25353174674140870810633541206603114467240192089118075990529821872467908635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4553903033991154832994808680895413042289030087304206135525378555886271602612147644435111351174567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23053504451616702783225 : Int) * (5165501599912956449986403327350319914860681814699305460830168277609080352 : Int) * (4553903033991154832994808680895413042289030087304206135525378555886271602612147644435111351174567 : Int) = (23816582825685308389150043731399328127779802463230784636220619187421668705739054210722212539040 : Int) * 898093255089654853852921 * 25353174674140870810633541206603114467240192089118075990529821872467908635 := rfl
  have hBridge23 : ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH2) = N3.frac (23816582825685308389150043731399328127779802463230784636220619187421668705739054210722212539040) (4553903033991154832994808680895413042289030087304206135525378555886271602612147644435111351174567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4553903033991154832994808680895413042289030087304206135525378555886271602612147644435111351174567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13661709101973464498984426042686239126867090261912618406576135667658814807836442933305334053523701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4553903033991154832994808680895413042289030087304206135525378555886271602612147644435111351174567 + (23816582825685308389150043731399328127779802463230784636220619187421668705739054210722212539040 : Int) * 3) * (13661709101973464498984426042686239126867090261912618406576135667658814807836442933305334053523701 : Int) = (4625352782468210758162258812089611026672369494693898489434040413448536608729364807067277988791687 : Int) * 3 * 4553903033991154832994808680895413042289030087304206135525378555886271602612147644435111351174567 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH2)) = N3.frac (4625352782468210758162258812089611026672369494693898489434040413448536608729364807067277988791687) (13661709101973464498984426042686239126867090261912618406576135667658814807836442933305334053523701) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13661709101973464498984426042686239126867090261912618406576135667658814807836442933305334053523701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13661709101973464498984426042686239126867090261912618406576135667658814807836442933305334053523701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4625352782468210758162258812089611026672369494693898489434040413448536608729364807067277988791687 : Int) * 13661709101973464498984426042686239126867090261912618406576135667658814807836442933305334053523701 = (4625352782468210758162258812089611026672369494693898489434040413448536608729364807067277988791687 : Int) * 13661709101973464498984426042686239126867090261912618406576135667658814807836442933305334053523701 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH2)) = q11EdgeS000G007082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082E0LogY ^ 2) 1 4 q11EdgeS000G007082E0LogH2 q11EdgeS000G007082E0LogH1 q11EdgeS000G007082E0LogH2_exact hBridge32
theorem q11EdgeS000G007082E0LogH0_exact : hsum (q11EdgeS000G007082E0LogY ^ 2) 0 6 = q11EdgeS000G007082E0LogH0 := by
  have hBridge1 : q11EdgeS000G007082E0LogY = N3.frac (-151833805365) (947677822411) := rfl
  have hInt2 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151833805365 : Int) * (-151833805365 : Int) * (898093255089654853852921 : Int) = (23053504451616702783225 : Int) * 947677822411 * 947677822411 := rfl
  have hBridge6 : (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) = N3.frac (23053504451616702783225) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E0LogY ^ 2) = (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) := pow_two q11EdgeS000G007082E0LogY
  have hBridge8 : (q11EdgeS000G007082E0LogY ^ 2) = N3.frac (23053504451616702783225) (898093255089654853852921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E0LogH0 = N3.frac (4125373129480080929284021433056232164683647926586303996772427007888987538568724115473664614804286120796948940721361543732) (4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082E0LogH1 = N3.frac (4625352782468210758162258812089611026672369494693898489434040413448536608729364807067277988791687) (13661709101973464498984426042686239126867090261912618406576135667658814807836442933305334053523701) := rfl
  have hInt19 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13661709101973464498984426042686239126867090261912618406576135667658814807836442933305334053523701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23053504451616702783225 : Int) * (4625352782468210758162258812089611026672369494693898489434040413448536608729364807067277988791687 : Int) * (4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207 : Int) = (35543530320309533137881787221455457603272865087632969895431047070069771648936566427011650492789413283937150242547683525 : Int) * 898093255089654853852921 * 13661709101973464498984426042686239126867090261912618406576135667658814807836442933305334053523701 := rfl
  have hBridge23 : ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH1) = N3.frac (35543530320309533137881787221455457603272865087632969895431047070069771648936566427011650492789413283937150242547683525) (4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207 + (35543530320309533137881787221455457603272865087632969895431047070069771648936566427011650492789413283937150242547683525 : Int) * 1) * (4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207 : Int) = (4125373129480080929284021433056232164683647926586303996772427007888987538568724115473664614804286120796948940721361543732 : Int) * 1 * 4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH1)) = N3.frac (4125373129480080929284021433056232164683647926586303996772427007888987538568724115473664614804286120796948940721361543732) (4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4125373129480080929284021433056232164683647926586303996772427007888987538568724115473664614804286120796948940721361543732 : Int) * 4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207 = (4125373129480080929284021433056232164683647926586303996772427007888987538568724115473664614804286120796948940721361543732 : Int) * 4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082E0LogY ^ 2) * q11EdgeS000G007082E0LogH1)) = q11EdgeS000G007082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082E0LogY ^ 2) 0 5 q11EdgeS000G007082E0LogH1 q11EdgeS000G007082E0LogH0 q11EdgeS000G007082E0LogH1_exact hBridge32
theorem q11EdgeS000G007082E0LogP0_exact : (q11EdgeS000G007082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082E0LogP0 := by
  have hBridge1 : q11EdgeS000G007082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082E0LogP1_exact : (q11EdgeS000G007082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082E0LogP1 := by
  have hBridge1 : q11EdgeS000G007082E0LogP1 = N3.frac (23053504451616702783225) (898093255089654853852921) := rfl
  have hBridge2 : q11EdgeS000G007082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082E0LogY = N3.frac (-151833805365) (947677822411) := rfl
  have hInt4 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151833805365 : Int) * (-151833805365 : Int) * (898093255089654853852921 : Int) = (23053504451616702783225 : Int) * 947677822411 * 947677822411 := rfl
  have hBridge8 : (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) = N3.frac (23053504451616702783225) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E0LogY ^ 2) = (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) := pow_two q11EdgeS000G007082E0LogY
  have hBridge10 : (q11EdgeS000G007082E0LogY ^ 2) = N3.frac (23053504451616702783225) (898093255089654853852921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23053504451616702783225 : Int) * (898093255089654853852921 : Int) = (23053504451616702783225 : Int) * 1 * 898093255089654853852921 := rfl
  have hBridge15 : (q11EdgeS000G007082E0LogP0 * (q11EdgeS000G007082E0LogY ^ 2)) = N3.frac (23053504451616702783225) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23053504451616702783225 : Int) * 898093255089654853852921 = (23053504451616702783225 : Int) * 898093255089654853852921 := rfl
  have hBridge19 : (q11EdgeS000G007082E0LogP0 * (q11EdgeS000G007082E0LogY ^ 2)) = q11EdgeS000G007082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E0LogY ^ 2) 0 q11EdgeS000G007082E0LogP0 q11EdgeS000G007082E0LogP1 q11EdgeS000G007082E0LogP0_exact hBridge19
theorem q11EdgeS000G007082E0LogP2_exact : (q11EdgeS000G007082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082E0LogP2 := by
  have hBridge1 : q11EdgeS000G007082E0LogP2 = N3.frac (531464067500711132117423573591787461341400625) (806571494837531864054676217115098623478700232241) := rfl
  have hBridge2 : q11EdgeS000G007082E0LogP1 = N3.frac (23053504451616702783225) (898093255089654853852921) := rfl
  have hBridge3 : q11EdgeS000G007082E0LogY = N3.frac (-151833805365) (947677822411) := rfl
  have hInt4 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151833805365 : Int) * (-151833805365 : Int) * (898093255089654853852921 : Int) = (23053504451616702783225 : Int) * 947677822411 * 947677822411 := rfl
  have hBridge8 : (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) = N3.frac (23053504451616702783225) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E0LogY ^ 2) = (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) := pow_two q11EdgeS000G007082E0LogY
  have hBridge10 : (q11EdgeS000G007082E0LogY ^ 2) = N3.frac (23053504451616702783225) (898093255089654853852921) := hBridge9.trans hBridge8
  have hInt11 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (806571494837531864054676217115098623478700232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23053504451616702783225 : Int) * (23053504451616702783225 : Int) * (806571494837531864054676217115098623478700232241 : Int) = (531464067500711132117423573591787461341400625 : Int) * 898093255089654853852921 * 898093255089654853852921 := rfl
  have hBridge15 : (q11EdgeS000G007082E0LogP1 * (q11EdgeS000G007082E0LogY ^ 2)) = N3.frac (531464067500711132117423573591787461341400625) (806571494837531864054676217115098623478700232241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (806571494837531864054676217115098623478700232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (806571494837531864054676217115098623478700232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (531464067500711132117423573591787461341400625 : Int) * 806571494837531864054676217115098623478700232241 = (531464067500711132117423573591787461341400625 : Int) * 806571494837531864054676217115098623478700232241 := rfl
  have hBridge19 : (q11EdgeS000G007082E0LogP1 * (q11EdgeS000G007082E0LogY ^ 2)) = q11EdgeS000G007082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E0LogY ^ 2) 1 q11EdgeS000G007082E0LogP1 q11EdgeS000G007082E0LogP2 q11EdgeS000G007082E0LogP1_exact hBridge19
theorem q11EdgeS000G007082E0LogP3_exact : (q11EdgeS000G007082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082E0LogP3 := by
  have hBridge1 : q11EdgeS000G007082E0LogP3 = N3.frac (12252109246001963899546041233294154102430250676423580732357254515625) (724376419261167737446672605902946127635434059689087885443709196356225961) := rfl
  have hBridge2 : q11EdgeS000G007082E0LogP2 = N3.frac (531464067500711132117423573591787461341400625) (806571494837531864054676217115098623478700232241) := rfl
  have hBridge3 : q11EdgeS000G007082E0LogY = N3.frac (-151833805365) (947677822411) := rfl
  have hInt4 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151833805365 : Int) * (-151833805365 : Int) * (898093255089654853852921 : Int) = (23053504451616702783225 : Int) * 947677822411 * 947677822411 := rfl
  have hBridge8 : (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) = N3.frac (23053504451616702783225) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E0LogY ^ 2) = (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) := pow_two q11EdgeS000G007082E0LogY
  have hBridge10 : (q11EdgeS000G007082E0LogY ^ 2) = N3.frac (23053504451616702783225) (898093255089654853852921) := hBridge9.trans hBridge8
  have hInt11 : (806571494837531864054676217115098623478700232241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (724376419261167737446672605902946127635434059689087885443709196356225961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (531464067500711132117423573591787461341400625 : Int) * (23053504451616702783225 : Int) * (724376419261167737446672605902946127635434059689087885443709196356225961 : Int) = (12252109246001963899546041233294154102430250676423580732357254515625 : Int) * 806571494837531864054676217115098623478700232241 * 898093255089654853852921 := rfl
  have hBridge15 : (q11EdgeS000G007082E0LogP2 * (q11EdgeS000G007082E0LogY ^ 2)) = N3.frac (12252109246001963899546041233294154102430250676423580732357254515625) (724376419261167737446672605902946127635434059689087885443709196356225961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (724376419261167737446672605902946127635434059689087885443709196356225961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (724376419261167737446672605902946127635434059689087885443709196356225961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12252109246001963899546041233294154102430250676423580732357254515625 : Int) * 724376419261167737446672605902946127635434059689087885443709196356225961 = (12252109246001963899546041233294154102430250676423580732357254515625 : Int) * 724376419261167737446672605902946127635434059689087885443709196356225961 := rfl
  have hBridge19 : (q11EdgeS000G007082E0LogP2 * (q11EdgeS000G007082E0LogY ^ 2)) = q11EdgeS000G007082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E0LogY ^ 2) 2 q11EdgeS000G007082E0LogP2 q11EdgeS000G007082E0LogP3 q11EdgeS000G007082E0LogP2_exact hBridge19
theorem q11EdgeS000G007082E0LogP4_exact : (q11EdgeS000G007082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082E0LogP4 := by
  have hBridge1 : q11EdgeS000G007082E0LogP4 = N3.frac (282454055044400438585312145791842328935258810256067566503340667824765989221680636750390625) (650557576284450690427829811556487577469861441043458019360768365126610228944592520633587335882081) := rfl
  have hBridge2 : q11EdgeS000G007082E0LogP3 = N3.frac (12252109246001963899546041233294154102430250676423580732357254515625) (724376419261167737446672605902946127635434059689087885443709196356225961) := rfl
  have hBridge3 : q11EdgeS000G007082E0LogY = N3.frac (-151833805365) (947677822411) := rfl
  have hInt4 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151833805365 : Int) * (-151833805365 : Int) * (898093255089654853852921 : Int) = (23053504451616702783225 : Int) * 947677822411 * 947677822411 := rfl
  have hBridge8 : (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) = N3.frac (23053504451616702783225) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E0LogY ^ 2) = (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) := pow_two q11EdgeS000G007082E0LogY
  have hBridge10 : (q11EdgeS000G007082E0LogY ^ 2) = N3.frac (23053504451616702783225) (898093255089654853852921) := hBridge9.trans hBridge8
  have hInt11 : (724376419261167737446672605902946127635434059689087885443709196356225961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (650557576284450690427829811556487577469861441043458019360768365126610228944592520633587335882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12252109246001963899546041233294154102430250676423580732357254515625 : Int) * (23053504451616702783225 : Int) * (650557576284450690427829811556487577469861441043458019360768365126610228944592520633587335882081 : Int) = (282454055044400438585312145791842328935258810256067566503340667824765989221680636750390625 : Int) * 724376419261167737446672605902946127635434059689087885443709196356225961 * 898093255089654853852921 := rfl
  have hBridge15 : (q11EdgeS000G007082E0LogP3 * (q11EdgeS000G007082E0LogY ^ 2)) = N3.frac (282454055044400438585312145791842328935258810256067566503340667824765989221680636750390625) (650557576284450690427829811556487577469861441043458019360768365126610228944592520633587335882081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (650557576284450690427829811556487577469861441043458019360768365126610228944592520633587335882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (650557576284450690427829811556487577469861441043458019360768365126610228944592520633587335882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (282454055044400438585312145791842328935258810256067566503340667824765989221680636750390625 : Int) * 650557576284450690427829811556487577469861441043458019360768365126610228944592520633587335882081 = (282454055044400438585312145791842328935258810256067566503340667824765989221680636750390625 : Int) * 650557576284450690427829811556487577469861441043458019360768365126610228944592520633587335882081 := rfl
  have hBridge19 : (q11EdgeS000G007082E0LogP3 * (q11EdgeS000G007082E0LogY ^ 2)) = q11EdgeS000G007082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E0LogY ^ 2) 3 q11EdgeS000G007082E0LogP3 q11EdgeS000G007082E0LogP4 q11EdgeS000G007082E0LogP3_exact hBridge19
theorem q11EdgeS000G007082E0LogP5_exact : (q11EdgeS000G007082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082E0LogP5 := by
  have hBridge1 : q11EdgeS000G007082E0LogP5 = N3.frac (6511555815343274715431914797663570731514421208829958153262121635273818191663295977162975249622227993043447265625) (584261371308538770878019949404968101011482151642667289553856565831273966702826792720950423473070958216144541496973408601) := rfl
  have hBridge2 : q11EdgeS000G007082E0LogP4 = N3.frac (282454055044400438585312145791842328935258810256067566503340667824765989221680636750390625) (650557576284450690427829811556487577469861441043458019360768365126610228944592520633587335882081) := rfl
  have hBridge3 : q11EdgeS000G007082E0LogY = N3.frac (-151833805365) (947677822411) := rfl
  have hInt4 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151833805365 : Int) * (-151833805365 : Int) * (898093255089654853852921 : Int) = (23053504451616702783225 : Int) * 947677822411 * 947677822411 := rfl
  have hBridge8 : (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) = N3.frac (23053504451616702783225) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E0LogY ^ 2) = (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) := pow_two q11EdgeS000G007082E0LogY
  have hBridge10 : (q11EdgeS000G007082E0LogY ^ 2) = N3.frac (23053504451616702783225) (898093255089654853852921) := hBridge9.trans hBridge8
  have hInt11 : (650557576284450690427829811556487577469861441043458019360768365126610228944592520633587335882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (584261371308538770878019949404968101011482151642667289553856565831273966702826792720950423473070958216144541496973408601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (282454055044400438585312145791842328935258810256067566503340667824765989221680636750390625 : Int) * (23053504451616702783225 : Int) * (584261371308538770878019949404968101011482151642667289553856565831273966702826792720950423473070958216144541496973408601 : Int) = (6511555815343274715431914797663570731514421208829958153262121635273818191663295977162975249622227993043447265625 : Int) * 650557576284450690427829811556487577469861441043458019360768365126610228944592520633587335882081 * 898093255089654853852921 := rfl
  have hBridge15 : (q11EdgeS000G007082E0LogP4 * (q11EdgeS000G007082E0LogY ^ 2)) = N3.frac (6511555815343274715431914797663570731514421208829958153262121635273818191663295977162975249622227993043447265625) (584261371308538770878019949404968101011482151642667289553856565831273966702826792720950423473070958216144541496973408601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (584261371308538770878019949404968101011482151642667289553856565831273966702826792720950423473070958216144541496973408601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (584261371308538770878019949404968101011482151642667289553856565831273966702826792720950423473070958216144541496973408601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6511555815343274715431914797663570731514421208829958153262121635273818191663295977162975249622227993043447265625 : Int) * 584261371308538770878019949404968101011482151642667289553856565831273966702826792720950423473070958216144541496973408601 = (6511555815343274715431914797663570731514421208829958153262121635273818191663295977162975249622227993043447265625 : Int) * 584261371308538770878019949404968101011482151642667289553856565831273966702826792720950423473070958216144541496973408601 := rfl
  have hBridge19 : (q11EdgeS000G007082E0LogP4 * (q11EdgeS000G007082E0LogY ^ 2)) = q11EdgeS000G007082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E0LogY ^ 2) 4 q11EdgeS000G007082E0LogP4 q11EdgeS000G007082E0LogP5 q11EdgeS000G007082E0LogP4_exact hBridge19
theorem q11EdgeS000G007082E0LogP6_exact : (q11EdgeS000G007082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082E0LogP6 := by
  have hBridge1 : q11EdgeS000G007082E0LogP6 = N3.frac (150114180975966812339572537851182523973231222105766833567082465427365397810716416916628435390762221982027725707605116663934453369140625) (524721196781631061888114398541762871499592303775475044257911953644605490819155918248813526250558712821417927180012157026252855626171647290373521) := rfl
  have hBridge2 : q11EdgeS000G007082E0LogP5 = N3.frac (6511555815343274715431914797663570731514421208829958153262121635273818191663295977162975249622227993043447265625) (584261371308538770878019949404968101011482151642667289553856565831273966702826792720950423473070958216144541496973408601) := rfl
  have hBridge3 : q11EdgeS000G007082E0LogY = N3.frac (-151833805365) (947677822411) := rfl
  have hInt4 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151833805365 : Int) * (-151833805365 : Int) * (898093255089654853852921 : Int) = (23053504451616702783225 : Int) * 947677822411 * 947677822411 := rfl
  have hBridge8 : (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) = N3.frac (23053504451616702783225) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E0LogY ^ 2) = (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) := pow_two q11EdgeS000G007082E0LogY
  have hBridge10 : (q11EdgeS000G007082E0LogY ^ 2) = N3.frac (23053504451616702783225) (898093255089654853852921) := hBridge9.trans hBridge8
  have hInt11 : (584261371308538770878019949404968101011482151642667289553856565831273966702826792720950423473070958216144541496973408601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (524721196781631061888114398541762871499592303775475044257911953644605490819155918248813526250558712821417927180012157026252855626171647290373521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6511555815343274715431914797663570731514421208829958153262121635273818191663295977162975249622227993043447265625 : Int) * (23053504451616702783225 : Int) * (524721196781631061888114398541762871499592303775475044257911953644605490819155918248813526250558712821417927180012157026252855626171647290373521 : Int) = (150114180975966812339572537851182523973231222105766833567082465427365397810716416916628435390762221982027725707605116663934453369140625 : Int) * 584261371308538770878019949404968101011482151642667289553856565831273966702826792720950423473070958216144541496973408601 * 898093255089654853852921 := rfl
  have hBridge15 : (q11EdgeS000G007082E0LogP5 * (q11EdgeS000G007082E0LogY ^ 2)) = N3.frac (150114180975966812339572537851182523973231222105766833567082465427365397810716416916628435390762221982027725707605116663934453369140625) (524721196781631061888114398541762871499592303775475044257911953644605490819155918248813526250558712821417927180012157026252855626171647290373521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (524721196781631061888114398541762871499592303775475044257911953644605490819155918248813526250558712821417927180012157026252855626171647290373521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (524721196781631061888114398541762871499592303775475044257911953644605490819155918248813526250558712821417927180012157026252855626171647290373521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150114180975966812339572537851182523973231222105766833567082465427365397810716416916628435390762221982027725707605116663934453369140625 : Int) * 524721196781631061888114398541762871499592303775475044257911953644605490819155918248813526250558712821417927180012157026252855626171647290373521 = (150114180975966812339572537851182523973231222105766833567082465427365397810716416916628435390762221982027725707605116663934453369140625 : Int) * 524721196781631061888114398541762871499592303775475044257911953644605490819155918248813526250558712821417927180012157026252855626171647290373521 := rfl
  have hBridge19 : (q11EdgeS000G007082E0LogP5 * (q11EdgeS000G007082E0LogY ^ 2)) = q11EdgeS000G007082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E0LogY ^ 2) 5 q11EdgeS000G007082E0LogP5 q11EdgeS000G007082E0LogP6 q11EdgeS000G007082E0LogP5_exact hBridge19
def q11EdgeS000G007082E0LogPositive : QI := ⟨((965494005009 : Rat) / 549755813888), ((1930988010227 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082E0LogPositive_exact : logPos q11EdgeS000G007082E0LogArgument q11EdgeS000G007082E0LogK = q11EdgeS000G007082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082E0LogArgument q11EdgeS000G007082E0LogK q11EdgeS000G007082E0LogDown q11EdgeS000G007082E0LogUp q11EdgeS000G007082E0LogY q11EdgeS000G007082E0LogH0 q11EdgeS000G007082E0LogP6 q11EdgeS000G007082E0LogPositive
    q11EdgeS000G007082E0LogDown_exact q11EdgeS000G007082E0LogUp_exact q11EdgeS000G007082E0LogY_exact q11EdgeS000G007082E0LogH0_exact q11EdgeS000G007082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082E0LogDown = N3.frac (397922008523) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G007082E0LogUp = N3.frac (795844017047) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082E0LogY = N3.frac (-151833805365) (947677822411) := rfl
  have hBridge7 : q11EdgeS000G007082E0LogH0 = N3.frac (4125373129480080929284021433056232164683647926586303996772427007888987538568724115473664614804286120796948940721361543732) (4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207) := rfl
  have hBridge8 : q11EdgeS000G007082E0LogP6 = N3.frac (150114180975966812339572537851182523973231222105766833567082465427365397810716416916628435390762221982027725707605116663934453369140625) (524721196781631061888114398541762871499592303775475044257911953644605490819155918248813526250558712821417927180012157026252855626171647290373521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (397922008523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397922008522 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (947677822411 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947677822410 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-151833805365 : Int) * 1 < (0 : Int) * 947677822411 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151833805364 rfl
  have hBridge16 : q11EdgeS000G007082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G007082E0LogY) = N3.frac (151833805365) (947677822411) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-151833805365) (947677822411))
  have hInt18 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3875840808563785151972338857088615956060355043834210764921248786098114665648223115387282940266737297668127197049130502071174725699077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-151833805365 : Int) * (4125373129480080929284021433056232164683647926586303996772427007888987538568724115473664614804286120796948940721361543732 : Int) * (3875840808563785151972338857088615956060355043834210764921248786098114665648223115387282940266737297668127197049130502071174725699077 : Int) = (-626371100799479551461358439071148331592829626083490689920666270514485853457954088025210177907481676432854824151330131328800423722180 : Int) * 947677822411 * 4089829599159771396146139645834776707080375061498671026876995960818917766919787549046652964311496707513011790478813860207 := rfl
  have hBridge22 : (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogH0) = N3.frac (-626371100799479551461358439071148331592829626083490689920666270514485853457954088025210177907481676432854824151330131328800423722180) (3875840808563785151972338857088615956060355043834210764921248786098114665648223115387282940266737297668127197049130502071174725699077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3875840808563785151972338857088615956060355043834210764921248786098114665648223115387282940266737297668127197049130502071174725699077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3875840808563785151972338857088615956060355043834210764921248786098114665648223115387282940266737297668127197049130502071174725699077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-626371100799479551461358439071148331592829626083490689920666270514485853457954088025210177907481676432854824151330131328800423722180 : Int) * (3875840808563785151972338857088615956060355043834210764921248786098114665648223115387282940266737297668127197049130502071174725699077 : Int) = (-1252742201598959102922716878142296663185659252166981379841332541028971706915908176050420355814963352865709648302660262657600847444360 : Int) * 1 * 3875840808563785151972338857088615956060355043834210764921248786098114665648223115387282940266737297668127197049130502071174725699077 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogH0)) = N3.frac (-1252742201598959102922716878142296663185659252166981379841332541028971706915908176050420355814963352865709648302660262657600847444360) (3875840808563785151972338857088615956060355043834210764921248786098114665648223115387282940266737297668127197049130502071174725699077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (524721196781631061888114398541762871499592303775475044257911953644605490819155918248813526250558712821417927180012157026252855626171647290373521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (497266641138909946214925827332912831903864048516237003809411849687686506536671533211118739041531666538704447151311290975146299578880716564649926984094779131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151833805365 : Int) * (150114180975966812339572537851182523973231222105766833567082465427365397810716416916628435390762221982027725707605116663934453369140625 : Int) * (497266641138909946214925827332912831903864048516237003809411849687686506536671533211118739041531666538704447151311290975146299578880716564649926984094779131 : Int) = (22792407336831330727466136999395542680041035847348086851896747726602939355928113557329555291145468931414122233122122183829941907967766153564453125 : Int) * 947677822411 * 524721196781631061888114398541762871499592303775475044257911953644605490819155918248813526250558712821417927180012157026252855626171647290373521 := rfl
  have hBridge32 : ((-q11EdgeS000G007082E0LogY) * q11EdgeS000G007082E0LogP6) = N3.frac (22792407336831330727466136999395542680041035847348086851896747726602939355928113557329555291145468931414122233122122183829941907967766153564453125) (497266641138909946214925827332912831903864048516237003809411849687686506536671533211118739041531666538704447151311290975146299578880716564649926984094779131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (947677822411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-151833805365 : Int) * (-151833805365 : Int) * (898093255089654853852921 : Int) = (23053504451616702783225 : Int) * 947677822411 * 947677822411 := rfl
  have hBridge37 : (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) = N3.frac (23053504451616702783225) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G007082E0LogY ^ 2) = (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogY) := pow_two q11EdgeS000G007082E0LogY
  have hBridge39 : (q11EdgeS000G007082E0LogY ^ 2) = N3.frac (23053504451616702783225) (898093255089654853852921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 898093255089654853852921 - (23053504451616702783225 : Int) * 1) * (898093255089654853852921 : Int) = (875039750638038151069696 : Int) * 1 * 898093255089654853852921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G007082E0LogY ^ 2)) = N3.frac (875039750638038151069696) (898093255089654853852921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (497266641138909946214925827332912831903864048516237003809411849687686506536671533211118739041531666538704447151311290975146299578880716564649926984094779131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (898093255089654853852921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (484502110662626674538871492191636413073028851315060169061297799943545160295020240583539844277778707519836884212258700483721841286681300738010552166992838656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (875039750638038151069696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22792407336831330727466136999395542680041035847348086851896747726602939355928113557329555291145468931414122233122122183829941907967766153564453125 : Int) * 898093255089654853852921 * (484502110662626674538871492191636413073028851315060169061297799943545160295020240583539844277778707519836884212258700483721841286681300738010552166992838656 : Int) = (22792407336831330727466136999395542680041035847348086851896747726602939355928113557329555291145468931414122233122122183829941907967766153564453125 : Int) * 497266641138909946214925827332912831903864048516237003809411849687686506536671533211118739041531666538704447151311290975146299578880716564649926984094779131 * (875039750638038151069696 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G007082E0LogY) * q11EdgeS000G007082E0LogP6) / ((1 : Rat) - (q11EdgeS000G007082E0LogY ^ 2))) = N3.frac (22792407336831330727466136999395542680041035847348086851896747726602939355928113557329555291145468931414122233122122183829941907967766153564453125) (484502110662626674538871492191636413073028851315060169061297799943545160295020240583539844277778707519836884212258700483721841286681300738010552166992838656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (484502110662626674538871492191636413073028851315060169061297799943545160295020240583539844277778707519836884212258700483721841286681300738010552166992838656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (242251055331313337269435746095818206536514425657530084530648899971772580147510120291769922138889353759918442106129350241860920643340650369005276083496419328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22792407336831330727466136999395542680041035847348086851896747726602939355928113557329555291145468931414122233122122183829941907967766153564453125 : Int) * (242251055331313337269435746095818206536514425657530084530648899971772580147510120291769922138889353759918442106129350241860920643340650369005276083496419328 : Int) = (22792407336831330727466136999395542680041035847348086851896747726602939355928113557329555291145468931414122233122122183829941907967766153564453125 : Int) * 1 * 484502110662626674538871492191636413073028851315060169061297799943545160295020240583539844277778707519836884212258700483721841286681300738010552166992838656 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G007082E0LogY) * q11EdgeS000G007082E0LogP6) / ((1 : Rat) - (q11EdgeS000G007082E0LogY ^ 2)))) = N3.frac (22792407336831330727466136999395542680041035847348086851896747726602939355928113557329555291145468931414122233122122183829941907967766153564453125) (242251055331313337269435746095818206536514425657530084530648899971772580147510120291769922138889353759918442106129350241860920643340650369005276083496419328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G007082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G007082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G007082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G007082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795844017047 : Int) * 549755813888 - (397922008523 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G007082E0LogUp - q11EdgeS000G007082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795844017046 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397922008523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (795844017046 : Int) = (1 : Int) * 1099511627776 * (397922008523 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G007082E0LogUp - q11EdgeS000G007082E0LogDown) / q11EdgeS000G007082E0LogDown) = N3.frac (1) (795844017046) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3875840808563785151972338857088615956060355043834210764921248786098114665648223115387282940266737297668127197049130502071174725699077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (242251055331313337269435746095818206536514425657530084530648899971772580147510120291769922138889353759918442106129350241860920643340650369005276083496419328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1252742201598959102922716878142296663185659252166981379841332541028971706915908176050420355814963352865709648302660262657600847444360 : Int) * 242251055331313337269435746095818206536514425657530084530648899971772580147510120291769922138889353759918442106129350241860920643340650369005276083496419328 - (22792407336831330727466136999395542680041035847348086851896747726602939355928113557329555291145468931414122233122122183829941907967766153564453125 : Int) * 3875840808563785151972338857088615956060355043834210764921248786098114665648223115387282940266737297668127197049130502071174725699077) * (1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296 : Int) = (-548099612009996897236268653295505840517528013266705076969969566189916517726444485234302291284027087730880166088611546490884616868226150243582702295872229155 : Int) * 3875840808563785151972338857088615956060355043834210764921248786098114665648223115387282940266737297668127197049130502071174725699077 * 242251055331313337269435746095818206536514425657530084530648899971772580147510120291769922138889353759918442106129350241860920643340650369005276083496419328 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082E0LogY) * q11EdgeS000G007082E0LogP6) / ((1 : Rat) - (q11EdgeS000G007082E0LogY ^ 2))))) = N3.frac (-548099612009996897236268653295505840517528013266705076969969566189916517726444485234302291284027087730880166088611546490884616868226150243582702295872229155) (1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G007082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (808600133571240120356583701453555796506691446114878936631461286450580626026425763150400855527985323104586169597103811117661688090984607974546877186048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-548099612009996897236268653295505840517528013266705076969969566189916517726444485234302291284027087730880166088611546490884616868226150243582702295872229155 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296) * (808600133571240120356583701453555796506691446114878936631461286450580626026425763150400855527985323104586169597103811117661688090984607974546877186048000000000000000000000 : Int) = (1420082446952818489789115477592863637848783509516785738798386467997957339391575382133080713381944704416918446083402854159299423118638933132997379910471284767614248869132673 : Int) * 1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082E0LogY) * q11EdgeS000G007082E0LogP6) / ((1 : Rat) - (q11EdgeS000G007082E0LogY ^ 2))))) + ((q11EdgeS000G007082E0LogK : Rat) * L2.lo)) = N3.frac (1420082446952818489789115477592863637848783509516785738798386467997957339391575382133080713381944704416918446083402854159299423118638933132997379910471284767614248869132673) (808600133571240120356583701453555796506691446114878936631461286450580626026425763150400855527985323104586169597103811117661688090984607974546877186048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3875840808563785151972338857088615956060355043834210764921248786098114665648223115387282940266737297668127197049130502071174725699077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (242251055331313337269435746095818206536514425657530084530648899971772580147510120291769922138889353759918442106129350241860920643340650369005276083496419328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1252742201598959102922716878142296663185659252166981379841332541028971706915908176050420355814963352865709648302660262657600847444360 : Int) * 242251055331313337269435746095818206536514425657530084530648899971772580147510120291769922138889353759918442106129350241860920643340650369005276083496419328 + (22792407336831330727466136999395542680041035847348086851896747726602939355928113557329555291145468931414122233122122183829941907967766153564453125 : Int) * 3875840808563785151972338857088615956060355043834210764921248786098114665648223115387282940266737297668127197049130502071174725699077) * (1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296 : Int) = (-548099611690903194520630023110979922525990415746130575107096350263362049554003334251308701481413313654843601048813835227174906294606963532033976145969885405 : Int) * 3875840808563785151972338857088615956060355043834210764921248786098114665648223115387282940266737297668127197049130502071174725699077 * 242251055331313337269435746095818206536514425657530084530648899971772580147510120291769922138889353759918442106129350241860920643340650369005276083496419328 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082E0LogY) * q11EdgeS000G007082E0LogP6) / ((1 : Rat) - (q11EdgeS000G007082E0LogY ^ 2))))) = N3.frac (-548099611690903194520630023110979922525990415746130575107096350263362049554003334251308701481413313654843601048813835227174906294606963532033976145969885405) (1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795844017046 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-548099611690903194520630023110979922525990415746130575107096350263362049554003334251308701481413313654843601048813835227174906294606963532033976145969885405 : Int) * 795844017046 + (1 : Int) * 1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296) * (1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296 : Int) = (-548099611688772428502417715404395399609148735963067151373923027808154637387376633203472913587512562985692323197920008235444453403518098801003024920064504029 : Int) * 1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296 * 795844017046 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082E0LogY) * q11EdgeS000G007082E0LogP6) / ((1 : Rat) - (q11EdgeS000G007082E0LogY ^ 2))))) + ((q11EdgeS000G007082E0LogUp - q11EdgeS000G007082E0LogDown) / q11EdgeS000G007082E0LogDown)) = N3.frac (-548099611688772428502417715404395399609148735963067151373923027808154637387376633203472913587512562985692323197920008235444453403518098801003024920064504029) (1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G007082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (808600133571240120356583701453555796506691446114878936631461286450580626026425763150400855527985323104586169597103811117661688090984607974546877186048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-548099611688772428502417715404395399609148735963067151373923027808154637387376633203472913587512562985692323197920008235444453403518098801003024920064504029 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296) * (808600133571240120356583701453555796506691446114878936631461286450580626026425763150400855527985323104586169597103811117661688090984607974546877186048000000000000000000000 : Int) = (1420082447105990252607899337824772446075863581906221558392442283370696183363882338867850821547500771536190206669000948472157265921133348319716681472455289162025865574909567 : Int) * 1695757387319193360886050222670727445755600979602710591714542299802408061032570842042389454972225476319429094742905451693026444503384552583036932584474935296 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082E0LogY) * q11EdgeS000G007082E0LogP6) / ((1 : Rat) - (q11EdgeS000G007082E0LogY ^ 2))))) + ((q11EdgeS000G007082E0LogUp - q11EdgeS000G007082E0LogDown) / q11EdgeS000G007082E0LogDown)) + ((q11EdgeS000G007082E0LogK : Rat) * L2.hi)) = N3.frac (1420082447105990252607899337824772446075863581906221558392442283370696183363882338867850821547500771536190206669000948472157265921133348319716681472455289162025865574909567) (808600133571240120356583701453555796506691446114878936631461286450580626026425763150400855527985323104586169597103811117661688090984607974546877186048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (808600133571240120356583701453555796506691446114878936631461286450580626026425763150400855527985323104586169597103811117661688090984607974546877186048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930988010018 : Int) * 808600133571240120356583701453555796506691446114878936631461286450580626026425763150400855527985323104586169597103811117661688090984607974546877186048000000000000000000000 ≤ (1420082446952818489789115477592863637848783509516785738798386467997957339391575382133080713381944704416918446083402854159299423118638933132997379910471284767614248869132673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200673135298019500710831105731847935714319594667309936152456526004590803153259773184234191433572287286222987598353180783482255631840710562292388316712662151632491535925248 rfl
  have hInt115 : (1420082446952818489789115477592863637848783509516785738798386467997957339391575382133080713381944704416918446083402854159299423118638933132997379910471284767614248869132673 : Int) * 1099511627776 < ((1930988010018 : Int)+1) * 808600133571240120356583701453555796506691446114878936631461286450580626026425763150400855527985323104586169597103811117661688090984607974546877186048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607926998273220619645752595721707860792371851447569000479004760445989822873165989966166664094413035818363181998750630334179432459143897412254488869335337848367508464074751 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082E0LogY) * q11EdgeS000G007082E0LogP6) / ((1 : Rat) - (q11EdgeS000G007082E0LogY ^ 2))))) + ((q11EdgeS000G007082E0LogK : Rat) * L2.lo))) = N3.frac (1930988010018) 1099511627776 := root129_rdn_cert (1930988010018 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (808600133571240120356583701453555796506691446114878936631461286450580626026425763150400855527985323104586169597103811117661688090984607974546877186048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930988010227 : Int)-1) * 808600133571240120356583701453555796506691446114878936631461286450580626026425763150400855527985323104586169597103811117661688090984607974546877186048000000000000000000000 < (1420082447105990252607899337824772446075863581906221558392442283370696183363882338867850821547500771536190206669000948472157265921133348319716681472455289162025865574909567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425979618680510738844347792741273298722990590913476211087519455619528455032588564158996896115829702712619371854655414568411247805956489471393965392982464084180076165332991 rfl
  have hInt119 : (1420082447105990252607899337824772446075863581906221558392442283370696183363882338867850821547500771536190206669000948472157265921133348319716681472455289162025865574909567 : Int) * 1099511627776 ≤ (1930988010227 : Int) * 808600133571240120356583701453555796506691446114878936631461286450580626026425763150400855527985323104586169597103811117661688090984607974546877186048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 382620514890729381512235908712282497783700855201402725543941830831052170993837198991403959412155620391966797742448396549250440285028118503152911793065535915819923834667008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082E0LogY) * q11EdgeS000G007082E0LogP6) / ((1 : Rat) - (q11EdgeS000G007082E0LogY ^ 2))))) + ((q11EdgeS000G007082E0LogUp - q11EdgeS000G007082E0LogDown) / q11EdgeS000G007082E0LogDown)) + ((q11EdgeS000G007082E0LogK : Rat) * L2.hi))) = N3.frac (1930988010227) 1099511627776 := root129_rup_cert (1930988010227 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G007082E0LogPositive.lo = N3.frac (965494005009) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G007082E0LogPositive.hi = N3.frac (1930988010227) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930988010018 : Int) * 549755813888 = (965494005009 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082E0LogY) * q11EdgeS000G007082E0LogP6) / ((1 : Rat) - (q11EdgeS000G007082E0LogY ^ 2))))) + ((q11EdgeS000G007082E0LogK : Rat) * L2.lo))) = q11EdgeS000G007082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930988010227 : Int) * 1099511627776 = (1930988010227 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G007082E0LogY * q11EdgeS000G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082E0LogY) * q11EdgeS000G007082E0LogP6) / ((1 : Rat) - (q11EdgeS000G007082E0LogY ^ 2))))) + ((q11EdgeS000G007082E0LogUp - q11EdgeS000G007082E0LogDown) / q11EdgeS000G007082E0LogDown)) + ((q11EdgeS000G007082E0LogK : Rat) * L2.hi))) = q11EdgeS000G007082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G007082E0LogValue : QI := ⟨((965494005009 : Rat) / 549755813888), ((1930988010227 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082E0LogValue_exact : logI q11EdgeS000G007082E0LogArgument = q11EdgeS000G007082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082E0LogArgument q11EdgeS000G007082E0LogK q11EdgeS000G007082E0LogPositive q11EdgeS000G007082E0LogValue q11EdgeS000G007082E0LogK_exact q11EdgeS000G007082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082E0LogArgument = N3.frac (144772764308035592734335661476232037903620561) (25001654585010863733774739594080414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001654585010863733774739594080414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001654585010863733774739594080414024999999 rfl
  have hInt7 : (0 : Int) * 25001654585010863733774739594080414025000000 < (144772764308035592734335661476232037903620561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144772764308035592734335661476232037903620560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082E0LogPositive.lo = N3.frac (965494005009) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G007082E0LogPositive.hi = N3.frac (1930988010227) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G007082E0LogValue.lo = N3.frac (965494005009) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G007082E0LogValue.hi = N3.frac (1930988010227) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (965494005009 : Int) * 549755813888 = (965494005009 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G007082E0LogPositive.lo = q11EdgeS000G007082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930988010227 : Int) * 1099511627776 = (1930988010227 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G007082E0LogPositive.hi = q11EdgeS000G007082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082E0AtanMagnitude : Rat := ((12031975148544318484169 : Rat) / 65866021950000000000)
def q11EdgeS000G007082E0AtanReduced : Rat := ((65866021950000000000 : Rat) / 12031975148544318484169)
def q11EdgeS000G007082E0AtanRatio : Rat := ((65866021950000000000 : Rat) / 12031975148544318484169)
def q11EdgeS000G007082E0AtanDown : Rat := ((3009499941 : Rat) / 549755813888)
def q11EdgeS000G007082E0AtanUp : Rat := ((6018999883 : Rat) / 1099511627776)
def q11EdgeS000G007082E0AtanIndex : Nat := 0
theorem q11EdgeS000G007082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082E0AtanArgument = q11EdgeS000G007082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082E0AtanArgument = N3.frac (12031975148544318484169) (65866021950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (0 : Int) * 65866021950000000000 ≤ (12031975148544318484169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031975148544318484169 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082E0AtanMagnitude = N3.frac (12031975148544318484169) (65866021950000000000) := rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031975148544318484169 : Int) * 65866021950000000000 = (12031975148544318484169 : Int) * 65866021950000000000 := rfl
  have hBridge11 : q11EdgeS000G007082E0AtanArgument = q11EdgeS000G007082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082E0AtanMagnitude = q11EdgeS000G007082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G007082E0AtanMagnitude = N3.frac (12031975148544318484169) (65866021950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (1 : Int) * 65866021950000000000 < (12031975148544318484169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11966109126594318484168 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031975148544318484169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031975148544318484169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65866021950000000000 * (12031975148544318484169 : Int) = (65866021950000000000 : Int) * 1 * (12031975148544318484169 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082E0AtanMagnitude) = N3.frac (65866021950000000000) (12031975148544318484169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082E0AtanReduced = N3.frac (65866021950000000000) (12031975148544318484169) := rfl
  have hInt14 : (12031975148544318484169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031975148544318484169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65866021950000000000 : Int) * 12031975148544318484169 = (65866021950000000000 : Int) * 12031975148544318484169 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082E0AtanMagnitude) = q11EdgeS000G007082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082E0AtanIndex_exact : atIdx q11EdgeS000G007082E0AtanReduced = q11EdgeS000G007082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G007082E0AtanReduced = N3.frac (65866021950000000000) (12031975148544318484169) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031975148544318484169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031975148544318484168 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (65866021950000000000 : Int) * 8 < (1 : Int) * 12031975148544318484169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11505046972944318484168 rfl
  have hBridge13 : q11EdgeS000G007082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082E0AtanIndex]
theorem q11EdgeS000G007082E0AtanRatio_exact : (q11EdgeS000G007082E0AtanReduced - (q11EdgeS000G007082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082E0AtanReduced * ((q11EdgeS000G007082E0AtanIndex : Rat) / 4)) = q11EdgeS000G007082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G007082E0AtanReduced = N3.frac (65866021950000000000) (12031975148544318484169) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031975148544318484169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031975148544318484169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65866021950000000000 : Int) * 1 - (0 : Int) * 12031975148544318484169) * (12031975148544318484169 : Int) = (65866021950000000000 : Int) * 12031975148544318484169 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082E0AtanReduced - ((q11EdgeS000G007082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (65866021950000000000) (12031975148544318484169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031975148544318484169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65866021950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031975148544318484169 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082E0AtanReduced * ((q11EdgeS000G007082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082E0AtanReduced * ((q11EdgeS000G007082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031975148544318484169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031975148544318484169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65866021950000000000 : Int) * 1 * (12031975148544318484169 : Int) = (65866021950000000000 : Int) * 12031975148544318484169 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082E0AtanReduced - ((q11EdgeS000G007082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082E0AtanReduced * ((q11EdgeS000G007082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65866021950000000000) (12031975148544318484169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082E0AtanRatio = N3.frac (65866021950000000000) (12031975148544318484169) := rfl
  have hInt35 : (12031975148544318484169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031975148544318484169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65866021950000000000 : Int) * 12031975148544318484169 = (65866021950000000000 : Int) * 12031975148544318484169 := rfl
  have hBridge38 : ((q11EdgeS000G007082E0AtanReduced - ((q11EdgeS000G007082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082E0AtanReduced * ((q11EdgeS000G007082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082E0AtanDown_exact : rdn q11EdgeS000G007082E0AtanRatio = q11EdgeS000G007082E0AtanDown := by
  have hBridge1 : q11EdgeS000G007082E0AtanRatio = N3.frac (65866021950000000000) (12031975148544318484169) := rfl
  have hInt2 : 0 < (12031975148544318484169 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6018999882 : Int) * 12031975148544318484169 ≤ (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10059060255216370131942 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 < ((6018999882 : Int)+1) * 12031975148544318484169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1972914893327948352226 rfl
  have hBridge5 : (rdn q11EdgeS000G007082E0AtanRatio) = N3.frac (6018999882) 1099511627776 := root129_rdn_cert (6018999882 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082E0AtanDown = N3.frac (3009499941) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6018999882 : Int) * 549755813888 = (3009499941 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082E0AtanRatio) = q11EdgeS000G007082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082E0AtanUp_exact : rup q11EdgeS000G007082E0AtanRatio = q11EdgeS000G007082E0AtanUp := by
  have hBridge1 : q11EdgeS000G007082E0AtanRatio = N3.frac (65866021950000000000) (12031975148544318484169) := rfl
  have hInt2 : 0 < (12031975148544318484169 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6018999883 : Int)-1) * 12031975148544318484169 < (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10059060255216370131941 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 ≤ (6018999883 : Int) * 12031975148544318484169 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1972914893327948352227 rfl
  have hBridge5 : (rup q11EdgeS000G007082E0AtanRatio) = N3.frac (6018999883) 1099511627776 := root129_rup_cert (6018999883 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082E0AtanUp = N3.frac (6018999883) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6018999883 : Int) * 1099511627776 = (6018999883 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082E0AtanRatio) = q11EdgeS000G007082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082E0AtanH0 : Rat := ((138693676392907811239035158346845528687909195061121051229577275181803959306252540250015361863179287419555763949416818659 : Rat) / (55 * 2 ^ 390))
def q11EdgeS000G007082E0AtanH1 : Rat := ((458895213639953529977038245619036299971634889508219066044971341407323072913847140466857510167343 : Rat) / (165 * 2 ^ 312))
def q11EdgeS000G007082E0AtanH2 : Rat := ((303670339121503098763668246569335879175621484897078069923161037998512659 : Rat) / (55 * 2 ^ 234))
def q11EdgeS000G007082E0AtanH3 : Rat := ((1004758956796531738699538537173002948110643131031 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G007082E0AtanH4 : Rat := ((3324464490131176319410655 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G007082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082E0AtanP1 : Rat := ((9057089894879003481 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G007082E0AtanP2 : Rat := ((82030877363919358325884489147610117361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G007082E0AtanP3 : Rat := ((742961030440812807276702385041911066567123065725137533641 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G007082E0AtanP4 : Rat := ((6729064841094377373936412255274393014104693749638364832627773805328193604321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G007082E0AtanP5 : Rat := ((60945745174261472632898407997081198210069073287374708184649076774983701199135262357614095641401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G007082E0AtanP6 : Rat := ((551991092753674374857296529047556837554620103779328511960430721040800721394050593310489009387873502024952406716881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G007082E0AtanH6_exact : hsum (-q11EdgeS000G007082E0AtanDown ^ 2) 6 0 = q11EdgeS000G007082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G007082E0AtanDown = N3.frac (3009499941) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3009499941 : Int) * (3009499941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9057089894879003481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E0AtanDown ^ 2) = (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) := pow_two q11EdgeS000G007082E0AtanDown
  have hBridge8 : (q11EdgeS000G007082E0AtanDown ^ 2) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082E0AtanDown ^ 2)) = N3.frac (-9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082E0AtanH5_exact : hsum (-q11EdgeS000G007082E0AtanDown ^ 2) 5 1 = q11EdgeS000G007082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G007082E0AtanDown = N3.frac (3009499941) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3009499941 : Int) * (3009499941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9057089894879003481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E0AtanDown ^ 2) = (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) := pow_two q11EdgeS000G007082E0AtanDown
  have hBridge8 : (q11EdgeS000G007082E0AtanDown ^ 2) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082E0AtanDown ^ 2)) = N3.frac (-9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9057089894879003481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH6)) = q11EdgeS000G007082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082E0AtanDown ^ 2) 5 0 q11EdgeS000G007082E0AtanH6 q11EdgeS000G007082E0AtanH5 q11EdgeS000G007082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b1b97864871d751 : q11EdgeS000G007082E0AtanH4 = N3.frac (3324464490131176319410655) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E0AtanH4_exact : hsum (-q11EdgeS000G007082E0AtanDown ^ 2) 4 2 = q11EdgeS000G007082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G007082E0AtanDown = N3.frac (3009499941) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3009499941 : Int) * (3009499941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9057089894879003481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E0AtanDown ^ 2) = (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) := pow_two q11EdgeS000G007082E0AtanDown
  have hBridge8 : (q11EdgeS000G007082E0AtanDown ^ 2) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082E0AtanDown ^ 2)) = N3.frac (-9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082E0AtanH4 = N3.frac (3324464490131176319410655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4b1b97864871d751
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9057089894879003481 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-9057089894879003481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH5) = N3.frac (-9057089894879003481) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-9057089894879003481 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324464490131176319410655 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH5)) = N3.frac (3324464490131176319410655) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324464490131176319410655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324464490131176319410655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH5)) = q11EdgeS000G007082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082E0AtanDown ^ 2) 4 1 q11EdgeS000G007082E0AtanH5 q11EdgeS000G007082E0AtanH4 q11EdgeS000G007082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e67e276f9e603ab4 : q11EdgeS000G007082E0AtanH3 = N3.frac (1004758956796531738699538537173002948110643131031) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E0AtanH3_exact : hsum (-q11EdgeS000G007082E0AtanDown ^ 2) 3 3 = q11EdgeS000G007082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G007082E0AtanDown = N3.frac (3009499941) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3009499941 : Int) * (3009499941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9057089894879003481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E0AtanDown ^ 2) = (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) := pow_two q11EdgeS000G007082E0AtanDown
  have hBridge8 : (q11EdgeS000G007082E0AtanDown ^ 2) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082E0AtanDown ^ 2)) = N3.frac (-9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082E0AtanH3 = N3.frac (1004758956796531738699538537173002948110643131031) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e67e276f9e603ab4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082E0AtanH4 = N3.frac (3324464490131176319410655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4b1b97864871d751
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9057089894879003481 : Int) * (3324464490131176319410655 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-3345552637716795070683617063089700401498895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH4) = N3.frac (-3345552637716795070683617063089700401498895) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-3345552637716795070683617063089700401498895 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004758956796531738699538537173002948110643131031 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH4)) = N3.frac (1004758956796531738699538537173002948110643131031) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004758956796531738699538537173002948110643131031 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004758956796531738699538537173002948110643131031 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH4)) = q11EdgeS000G007082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082E0AtanDown ^ 2) 3 2 q11EdgeS000G007082E0AtanH4 q11EdgeS000G007082E0AtanH3 q11EdgeS000G007082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d5e74a0f91b302a8 : q11EdgeS000G007082E0AtanH2 = N3.frac (303670339121503098763668246569335879175621484897078069923161037998512659) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E0AtanH2_exact : hsum (-q11EdgeS000G007082E0AtanDown ^ 2) 2 4 = q11EdgeS000G007082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G007082E0AtanDown = N3.frac (3009499941) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3009499941 : Int) * (3009499941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9057089894879003481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E0AtanDown ^ 2) = (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) := pow_two q11EdgeS000G007082E0AtanDown
  have hBridge8 : (q11EdgeS000G007082E0AtanDown ^ 2) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082E0AtanDown ^ 2)) = N3.frac (-9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082E0AtanH2 = N3.frac (303670339121503098763668246569335879175621484897078069923161037998512659) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d5e74a0f91b302a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082E0AtanH3 = N3.frac (1004758956796531738699538537173002948110643131031) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e67e276f9e603ab4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9057089894879003481 : Int) * (1004758956796531738699538537173002948110643131031 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-1300027456341576692202274170648146445461975683787700798005569731273 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH3) = N3.frac (-1300027456341576692202274170648146445461975683787700798005569731273) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-1300027456341576692202274170648146445461975683787700798005569731273 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303670339121503098763668246569335879175621484897078069923161037998512659 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH3)) = N3.frac (303670339121503098763668246569335879175621484897078069923161037998512659) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (303670339121503098763668246569335879175621484897078069923161037998512659 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303670339121503098763668246569335879175621484897078069923161037998512659 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH3)) = q11EdgeS000G007082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082E0AtanDown ^ 2) 2 3 q11EdgeS000G007082E0AtanH3 q11EdgeS000G007082E0AtanH2 q11EdgeS000G007082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cb62f7d752df4252 : q11EdgeS000G007082E0AtanH1 = N3.frac (458895213639953529977038245619036299971634889508219066044971341407323072913847140466857510167343) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E0AtanH1_exact : hsum (-q11EdgeS000G007082E0AtanDown ^ 2) 1 5 = q11EdgeS000G007082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G007082E0AtanDown = N3.frac (3009499941) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3009499941 : Int) * (3009499941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9057089894879003481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E0AtanDown ^ 2) = (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) := pow_two q11EdgeS000G007082E0AtanDown
  have hBridge8 : (q11EdgeS000G007082E0AtanDown ^ 2) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082E0AtanDown ^ 2)) = N3.frac (-9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082E0AtanH1 = N3.frac (458895213639953529977038245619036299971634889508219066044971341407323072913847140466857510167343) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cb62f7d752df4252
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082E0AtanH2 = N3.frac (303670339121503098763668246569335879175621484897078069923161037998512659) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d5e74a0f91b302a8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-9057089894879003481 : Int) * (303670339121503098763668246569335879175621484897078069923161037998512659 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-2750369559831845839066355276137383346636738947684166112793007743982098945784234046083565979 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH2) = N3.frac (-2750369559831845839066355276137383346636738947684166112793007743982098945784234046083565979) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-2750369559831845839066355276137383346636738947684166112793007743982098945784234046083565979 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (458895213639953529977038245619036299971634889508219066044971341407323072913847140466857510167343 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH2)) = N3.frac (458895213639953529977038245619036299971634889508219066044971341407323072913847140466857510167343) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (458895213639953529977038245619036299971634889508219066044971341407323072913847140466857510167343 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (458895213639953529977038245619036299971634889508219066044971341407323072913847140466857510167343 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH2)) = q11EdgeS000G007082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082E0AtanDown ^ 2) 1 4 q11EdgeS000G007082E0AtanH2 q11EdgeS000G007082E0AtanH1 q11EdgeS000G007082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_22bf4f266bf162a6 : q11EdgeS000G007082E0AtanH0 = N3.frac (138693676392907811239035158346845528687909195061121051229577275181803959306252540250015361863179287419555763949416818659) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E0AtanH0_exact : hsum (-q11EdgeS000G007082E0AtanDown ^ 2) 0 6 = q11EdgeS000G007082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G007082E0AtanDown = N3.frac (3009499941) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3009499941 : Int) * (3009499941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9057089894879003481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E0AtanDown ^ 2) = (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) := pow_two q11EdgeS000G007082E0AtanDown
  have hBridge8 : (q11EdgeS000G007082E0AtanDown ^ 2) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082E0AtanDown ^ 2)) = N3.frac (-9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082E0AtanH0 = N3.frac (138693676392907811239035158346845528687909195061121051229577275181803959306252540250015361863179287419555763949416818659) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_22bf4f266bf162a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082E0AtanH1 = N3.frac (458895213639953529977038245619036299971634889508219066044971341407323072913847140466857510167343) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cb62f7d752df4252
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-9057089894879003481 : Int) * (458895213639953529977038245619036299971634889508219066044971341407323072913847140466857510167343 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-1385418400755588187062805659991905971487170917321041600717601140981329417641102162855354015615636083566576463173661 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH1) = N3.frac (-1385418400755588187062805659991905971487170917321041600717601140981329417641102162855354015615636083566576463173661) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-1385418400755588187062805659991905971487170917321041600717601140981329417641102162855354015615636083566576463173661 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138693676392907811239035158346845528687909195061121051229577275181803959306252540250015361863179287419555763949416818659 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH1)) = N3.frac (138693676392907811239035158346845528687909195061121051229577275181803959306252540250015361863179287419555763949416818659) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138693676392907811239035158346845528687909195061121051229577275181803959306252540250015361863179287419555763949416818659 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138693676392907811239035158346845528687909195061121051229577275181803959306252540250015361863179287419555763949416818659 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082E0AtanDown ^ 2)) * q11EdgeS000G007082E0AtanH1)) = q11EdgeS000G007082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082E0AtanDown ^ 2) 0 5 q11EdgeS000G007082E0AtanH1 q11EdgeS000G007082E0AtanH0 q11EdgeS000G007082E0AtanH1_exact hBridge33
theorem q11EdgeS000G007082E0AtanP0_exact : (q11EdgeS000G007082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G007082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fe854eef16402810 : q11EdgeS000G007082E0AtanP1 = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E0AtanP1_exact : (q11EdgeS000G007082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G007082E0AtanP1 = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fe854eef16402810
  have hBridge2 : q11EdgeS000G007082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082E0AtanDown = N3.frac (3009499941) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3009499941 : Int) * (3009499941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9057089894879003481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E0AtanDown ^ 2) = (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) := pow_two q11EdgeS000G007082E0AtanDown
  have hBridge10 : (q11EdgeS000G007082E0AtanDown ^ 2) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9057089894879003481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9057089894879003481 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082E0AtanP0 * (q11EdgeS000G007082E0AtanDown ^ 2)) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9057089894879003481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (9057089894879003481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082E0AtanP0 * (q11EdgeS000G007082E0AtanDown ^ 2)) = q11EdgeS000G007082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E0AtanDown ^ 2) 0 q11EdgeS000G007082E0AtanP0 q11EdgeS000G007082E0AtanP1 q11EdgeS000G007082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_094e957957a7b110 : q11EdgeS000G007082E0AtanP2 = N3.frac (82030877363919358325884489147610117361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E0AtanP2_exact : (q11EdgeS000G007082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G007082E0AtanP2 = N3.frac (82030877363919358325884489147610117361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_094e957957a7b110
  have hBridge2 : q11EdgeS000G007082E0AtanP1 = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fe854eef16402810
  have hBridge3 : q11EdgeS000G007082E0AtanDown = N3.frac (3009499941) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3009499941 : Int) * (3009499941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9057089894879003481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E0AtanDown ^ 2) = (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) := pow_two q11EdgeS000G007082E0AtanDown
  have hBridge10 : (q11EdgeS000G007082E0AtanDown ^ 2) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9057089894879003481 : Int) * (9057089894879003481 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (82030877363919358325884489147610117361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082E0AtanP1 * (q11EdgeS000G007082E0AtanDown ^ 2)) = N3.frac (82030877363919358325884489147610117361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82030877363919358325884489147610117361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (82030877363919358325884489147610117361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082E0AtanP1 * (q11EdgeS000G007082E0AtanDown ^ 2)) = q11EdgeS000G007082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E0AtanDown ^ 2) 1 q11EdgeS000G007082E0AtanP1 q11EdgeS000G007082E0AtanP2 q11EdgeS000G007082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_469fcfa693c26e41 : q11EdgeS000G007082E0AtanP3 = N3.frac (742961030440812807276702385041911066567123065725137533641) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E0AtanP3_exact : (q11EdgeS000G007082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G007082E0AtanP3 = N3.frac (742961030440812807276702385041911066567123065725137533641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_469fcfa693c26e41
  have hBridge2 : q11EdgeS000G007082E0AtanP2 = N3.frac (82030877363919358325884489147610117361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_094e957957a7b110
  have hBridge3 : q11EdgeS000G007082E0AtanDown = N3.frac (3009499941) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3009499941 : Int) * (3009499941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9057089894879003481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E0AtanDown ^ 2) = (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) := pow_two q11EdgeS000G007082E0AtanDown
  have hBridge10 : (q11EdgeS000G007082E0AtanDown ^ 2) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82030877363919358325884489147610117361 : Int) * (9057089894879003481 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (742961030440812807276702385041911066567123065725137533641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082E0AtanP2 * (q11EdgeS000G007082E0AtanDown ^ 2)) = N3.frac (742961030440812807276702385041911066567123065725137533641) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (742961030440812807276702385041911066567123065725137533641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (742961030440812807276702385041911066567123065725137533641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082E0AtanP2 * (q11EdgeS000G007082E0AtanDown ^ 2)) = q11EdgeS000G007082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E0AtanDown ^ 2) 2 q11EdgeS000G007082E0AtanP2 q11EdgeS000G007082E0AtanP3 q11EdgeS000G007082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b74feec072d78e89 : q11EdgeS000G007082E0AtanP4 = N3.frac (6729064841094377373936412255274393014104693749638364832627773805328193604321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E0AtanP4_exact : (q11EdgeS000G007082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G007082E0AtanP4 = N3.frac (6729064841094377373936412255274393014104693749638364832627773805328193604321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b74feec072d78e89
  have hBridge2 : q11EdgeS000G007082E0AtanP3 = N3.frac (742961030440812807276702385041911066567123065725137533641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_469fcfa693c26e41
  have hBridge3 : q11EdgeS000G007082E0AtanDown = N3.frac (3009499941) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3009499941 : Int) * (3009499941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9057089894879003481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E0AtanDown ^ 2) = (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) := pow_two q11EdgeS000G007082E0AtanDown
  have hBridge10 : (q11EdgeS000G007082E0AtanDown ^ 2) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (742961030440812807276702385041911066567123065725137533641 : Int) * (9057089894879003481 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6729064841094377373936412255274393014104693749638364832627773805328193604321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082E0AtanP3 * (q11EdgeS000G007082E0AtanDown ^ 2)) = N3.frac (6729064841094377373936412255274393014104693749638364832627773805328193604321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6729064841094377373936412255274393014104693749638364832627773805328193604321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6729064841094377373936412255274393014104693749638364832627773805328193604321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082E0AtanP3 * (q11EdgeS000G007082E0AtanDown ^ 2)) = q11EdgeS000G007082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E0AtanDown ^ 2) 3 q11EdgeS000G007082E0AtanP3 q11EdgeS000G007082E0AtanP4 q11EdgeS000G007082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_790421bd142c48f3 : q11EdgeS000G007082E0AtanP5 = N3.frac (60945745174261472632898407997081198210069073287374708184649076774983701199135262357614095641401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E0AtanP5_exact : (q11EdgeS000G007082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G007082E0AtanP5 = N3.frac (60945745174261472632898407997081198210069073287374708184649076774983701199135262357614095641401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_790421bd142c48f3
  have hBridge2 : q11EdgeS000G007082E0AtanP4 = N3.frac (6729064841094377373936412255274393014104693749638364832627773805328193604321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b74feec072d78e89
  have hBridge3 : q11EdgeS000G007082E0AtanDown = N3.frac (3009499941) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3009499941 : Int) * (3009499941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9057089894879003481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E0AtanDown ^ 2) = (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) := pow_two q11EdgeS000G007082E0AtanDown
  have hBridge10 : (q11EdgeS000G007082E0AtanDown ^ 2) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6729064841094377373936412255274393014104693749638364832627773805328193604321 : Int) * (9057089894879003481 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (60945745174261472632898407997081198210069073287374708184649076774983701199135262357614095641401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082E0AtanP4 * (q11EdgeS000G007082E0AtanDown ^ 2)) = N3.frac (60945745174261472632898407997081198210069073287374708184649076774983701199135262357614095641401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60945745174261472632898407997081198210069073287374708184649076774983701199135262357614095641401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (60945745174261472632898407997081198210069073287374708184649076774983701199135262357614095641401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082E0AtanP4 * (q11EdgeS000G007082E0AtanDown ^ 2)) = q11EdgeS000G007082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E0AtanDown ^ 2) 4 q11EdgeS000G007082E0AtanP4 q11EdgeS000G007082E0AtanP5 q11EdgeS000G007082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_577b95546adc75f7 : q11EdgeS000G007082E0AtanP6 = N3.frac (551991092753674374857296529047556837554620103779328511960430721040800721394050593310489009387873502024952406716881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E0AtanP6_exact : (q11EdgeS000G007082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G007082E0AtanP6 = N3.frac (551991092753674374857296529047556837554620103779328511960430721040800721394050593310489009387873502024952406716881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_577b95546adc75f7
  have hBridge2 : q11EdgeS000G007082E0AtanP5 = N3.frac (60945745174261472632898407997081198210069073287374708184649076774983701199135262357614095641401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_790421bd142c48f3
  have hBridge3 : q11EdgeS000G007082E0AtanDown = N3.frac (3009499941) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3009499941 : Int) * (3009499941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9057089894879003481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E0AtanDown ^ 2) = (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanDown) := pow_two q11EdgeS000G007082E0AtanDown
  have hBridge10 : (q11EdgeS000G007082E0AtanDown ^ 2) = N3.frac (9057089894879003481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60945745174261472632898407997081198210069073287374708184649076774983701199135262357614095641401 : Int) * (9057089894879003481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (551991092753674374857296529047556837554620103779328511960430721040800721394050593310489009387873502024952406716881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082E0AtanP5 * (q11EdgeS000G007082E0AtanDown ^ 2)) = N3.frac (551991092753674374857296529047556837554620103779328511960430721040800721394050593310489009387873502024952406716881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (551991092753674374857296529047556837554620103779328511960430721040800721394050593310489009387873502024952406716881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (551991092753674374857296529047556837554620103779328511960430721040800721394050593310489009387873502024952406716881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082E0AtanP5 * (q11EdgeS000G007082E0AtanDown ^ 2)) = q11EdgeS000G007082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E0AtanDown ^ 2) 5 q11EdgeS000G007082E0AtanP5 q11EdgeS000G007082E0AtanP6 q11EdgeS000G007082E0AtanP5_exact hBridge19
def q11EdgeS000G007082E0AtanSeries : QI := ⟨((1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413 : Rat) / (715 * 2 ^ 507)), ((1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS000G007082E0AtanShifted : QI := ⟨((1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413 : Rat) / (715 * 2 ^ 507)), ((1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS000G007082E0AtanPositive : QI := ⟨((8944326658718105852151044422414214555614327166165296301338234275241819442046031090790336993495301493173937232691408083785932830961012844850568925956164070975488540787817 : Rat) / (13637542724609375 * 2 ^ 507)), ((8944326658723302749058328254417619554051409335191790247083952901207681107136220663252069162599158488563785232773993071128832792580642914146925331195169407467287001447319 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS000G007082E0AtanValue : QI := ⟨((1721089886419 : Rat) / 1099511627776), ((1721089886421 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f545e8d9b4d3245d : q11EdgeS000G007082E0AtanSeries.lo = N3.frac (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e25317afd1190c4f : q11EdgeS000G007082E0AtanSeries.hi = N3.frac (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E0AtanSeries_exact : atser q11EdgeS000G007082E0AtanRatio = q11EdgeS000G007082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082E0AtanRatio q11EdgeS000G007082E0AtanDown q11EdgeS000G007082E0AtanUp q11EdgeS000G007082E0AtanH0 q11EdgeS000G007082E0AtanP6 q11EdgeS000G007082E0AtanSeries
    q11EdgeS000G007082E0AtanDown_exact q11EdgeS000G007082E0AtanUp_exact q11EdgeS000G007082E0AtanH0_exact q11EdgeS000G007082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082E0AtanDown = N3.frac (3009499941) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G007082E0AtanUp = N3.frac (6018999883) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082E0AtanH0 = N3.frac (138693676392907811239035158346845528687909195061121051229577275181803959306252540250015361863179287419555763949416818659) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_22bf4f266bf162a6
  have hBridge7 : q11EdgeS000G007082E0AtanP6 = N3.frac (551991092753674374857296529047556837554620103779328511960430721040800721394050593310489009387873502024952406716881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_577b95546adc75f7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3009499941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3009499941 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (3009499941 : Int) * (138693676392907811239035158346845528687909195061121051229577275181803959306252540250015361863179287419555763949416818659 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (417398610921529150742315445941757276122376529949801295069270787114579779805733420813521356776331715561575113851979842738668199119 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanH0) = N3.frac (417398610921529150742315445941757276122376529949801295069270787114579779805733420813521356776331715561575113851979842738668199119) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3009499941 : Int) * (551991092753674374857296529047556837554620103779328511960430721040800721394050593310489009387873502024952406716881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1661217161074708558666245787588127088814775786601303033764534049306877229628152698318931668433953750459557648542261373204021 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanP6) = N3.frac (1661217161074708558666245787588127088814775786601303033764534049306877229628152698318931668433953750459557648542261373204021) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1661217161074708558666245787588127088814775786601303033764534049306877229628152698318931668433953750459557648542261373204021 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1661217161074708558666245787588127088814775786601303033764534049306877229628152698318931668433953750459557648542261373204021 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanP6) / (13 : Rat)) = N3.frac (1661217161074708558666245787588127088814775786601303033764534049306877229628152698318931668433953750459557648542261373204021) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((417398610921529150742315445941757276122376529949801295069270787114579779805733420813521356776331715561575113851979842738668199119 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1661217161074708558666245787588127088814775786601303033764534049306877229628152698318931668433953750459557648542261373204021 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanH0) - ((q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanP6) / (13 : Rat))) = N3.frac (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((417398610921529150742315445941757276122376529949801295069270787114579779805733420813521356776331715561575113851979842738668199119 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1661217161074708558666245787588127088814775786601303033764534049306877229628152698318931668433953750459557648542261373204021 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (1639962862896531345405128612188532599758326997514549522951044245597691623519705448514894954704470401645560475466605137051638225911773233576875194159162723 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanH0) + ((q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanP6) / (13 : Rat))) = N3.frac (1639962862896531345405128612188532599758326997514549522951044245597691623519705448514894954704470401645560475466605137051638225911773233576875194159162723) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6018999883 : Int) * 549755813888 - (3009499941 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G007082E0AtanUp - q11EdgeS000G007082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((1639962862896531345405128612188532599758326997514549522951044245597691623519705448514894954704470401645560475466605137051638225911773233576875194159162723 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanH0) + ((q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G007082E0AtanUp - q11EdgeS000G007082E0AtanDown)) = N3.frac (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082E0AtanSeries.lo = N3.frac (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f545e8d9b4d3245d
  have hBridge52 : q11EdgeS000G007082E0AtanSeries.hi = N3.frac (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e25317afd1190c4f
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanH0) - ((q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanP6) / (13 : Rat))) = q11EdgeS000G007082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanH0) + ((q11EdgeS000G007082E0AtanDown * q11EdgeS000G007082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G007082E0AtanUp - q11EdgeS000G007082E0AtanDown)) = q11EdgeS000G007082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_028a2747e3fd4284 : q11EdgeS000G007082E0AtanShifted.lo = N3.frac (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03bbb7ae9700c94a : q11EdgeS000G007082E0AtanShifted.hi = N3.frac (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E0AtanShifted_exact : atanS q11EdgeS000G007082E0AtanReduced = q11EdgeS000G007082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082E0AtanReduced q11EdgeS000G007082E0AtanRatio q11EdgeS000G007082E0AtanIndex q11EdgeS000G007082E0AtanSeries q11EdgeS000G007082E0AtanShifted
    q11EdgeS000G007082E0AtanIndex_exact q11EdgeS000G007082E0AtanRatio_exact q11EdgeS000G007082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082E0AtanSeries.lo = N3.frac (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f545e8d9b4d3245d
  have hBridge5 : q11EdgeS000G007082E0AtanSeries.hi = N3.frac (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e25317afd1190c4f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082E0AtanSeries.lo) = N3.frac (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082E0AtanSeries.hi) = N3.frac (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082E0AtanShifted.lo = N3.frac (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_028a2747e3fd4284
  have hBridge17 : q11EdgeS000G007082E0AtanShifted.hi = N3.frac (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03bbb7ae9700c94a
  have hInt18 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082E0AtanSeries.lo) = q11EdgeS000G007082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082E0AtanSeries.hi) = q11EdgeS000G007082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_315514084d6e28c8 : q11EdgeS000G007082E0AtanPositive.lo = N3.frac (8944326658718105852151044422414214555614327166165296301338234275241819442046031090790336993495301493173937232691408083785932830961012844850568925956164070975488540787817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8656699c6553a0d9 : q11EdgeS000G007082E0AtanPositive.hi = N3.frac (8944326658723302749058328254417619554051409335191790247083952901207681107136220663252069162599158488563785232773993071128832792580642914146925331195169407467287001447319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E0AtanPositive_exact : atanP q11EdgeS000G007082E0AtanMagnitude = q11EdgeS000G007082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082E0AtanMagnitude q11EdgeS000G007082E0AtanReduced q11EdgeS000G007082E0AtanShifted q11EdgeS000G007082E0AtanPositive
    q11EdgeS000G007082E0AtanReduced_exact q11EdgeS000G007082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082E0AtanMagnitude = N3.frac (12031975148544318484169) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (1 : Int) * 65866021950000000000 < (12031975148544318484169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11966109126594318484168 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082E0AtanShifted.lo = N3.frac (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_028a2747e3fd4284
  have hBridge24 : q11EdgeS000G007082E0AtanShifted.hi = N3.frac (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03bbb7ae9700c94a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (1639962863168998412479827641172644174380167074249198896975147562597727906006539041441668931558232469967142111133020695615091074467711380868219325506086243 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8944326658718105852151044422414214555614327166165296301338234275241819442046031090790336993495301493173937232691408083785932830961012844850568925956164070975488540787817 : Int) * 100000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082E0AtanShifted.hi) = N3.frac (8944326658718105852151044422414214555614327166165296301338234275241819442046031090790336993495301493173937232691408083785932830961012844850568925956164070975488540787817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (1639962862896531345405128612005798712040109056061262486316350265828066286993562114800796209280713906386463678651522653523903313361221892237226443106720413 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8944326658723302749058328254417619554051409335191790247083952901207681107136220663252069162599158488563785232773993071128832792580642914146925331195169407467287001447319 : Int) * 200000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082E0AtanShifted.lo) = N3.frac (8944326658723302749058328254417619554051409335191790247083952901207681107136220663252069162599158488563785232773993071128832792580642914146925331195169407467287001447319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082E0AtanPositive.lo = N3.frac (8944326658718105852151044422414214555614327166165296301338234275241819442046031090790336993495301493173937232691408083785932830961012844850568925956164070975488540787817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_315514084d6e28c8
  have hBridge46 : q11EdgeS000G007082E0AtanPositive.hi = N3.frac (8944326658723302749058328254417619554051409335191790247083952901207681107136220663252069162599158488563785232773993071128832792580642914146925331195169407467287001447319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8656699c6553a0d9
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8944326658718105852151044422414214555614327166165296301338234275241819442046031090790336993495301493173937232691408083785932830961012844850568925956164070975488540787817 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8944326658718105852151044422414214555614327166165296301338234275241819442046031090790336993495301493173937232691408083785932830961012844850568925956164070975488540787817 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082E0AtanShifted.hi) = q11EdgeS000G007082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8944326658723302749058328254417619554051409335191790247083952901207681107136220663252069162599158488563785232773993071128832792580642914146925331195169407467287001447319 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8944326658723302749058328254417619554051409335191790247083952901207681107136220663252069162599158488563785232773993071128832792580642914146925331195169407467287001447319 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082E0AtanShifted.lo) = q11EdgeS000G007082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082E0AtanValue_exact : atanI q11EdgeS000G007082E0AtanArgument = q11EdgeS000G007082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082E0AtanArgument q11EdgeS000G007082E0AtanMagnitude q11EdgeS000G007082E0AtanPositive q11EdgeS000G007082E0AtanValue
    q11EdgeS000G007082E0AtanMagnitude_exact q11EdgeS000G007082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082E0AtanArgument = N3.frac (12031975148544318484169) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (0 : Int) * 65866021950000000000 ≤ (12031975148544318484169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031975148544318484169 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082E0AtanPositive.lo = N3.frac (8944326658718105852151044422414214555614327166165296301338234275241819442046031090790336993495301493173937232691408083785932830961012844850568925956164070975488540787817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_315514084d6e28c8
  have hBridge10 : q11EdgeS000G007082E0AtanPositive.hi = N3.frac (8944326658723302749058328254417619554051409335191790247083952901207681107136220663252069162599158488563785232773993071128832792580642914146925331195169407467287001447319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8656699c6553a0d9
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1721089886419 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8944326658718105852151044422414214555614327166165296301338234275241819442046031090790336993495301493173937232691408083785932830961012844850568925956164070975488540787817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1845949227492943170778254265496383542025988859513692239269741982601167409032766928978080007881014892377726624083657217592246264296942249775935559768601678447639099604992 rfl
  have hInt13 : (8944326658718105852151044422414214555614327166165296301338234275241819442046031090790336993495301493173937232691408083785932830961012844850568925956164070975488540787817 : Int) * 1099511627776 < ((1721089886419 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3868099319005449009542621303917028064016245180820270955262858916297113021702932062090128283166400811633220590640965464955581710386427027648697978381798321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS000G007082E0AtanPositive.lo) = N3.frac (1721089886419) 1099511627776 := root129_rdn_cert (1721089886419 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1721089886421 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8944326658723302749058328254417619554051409335191790247083952901207681107136220663252069162599158488563785232773993071128832792580642914146925331195169407467287001447319 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1845949258906257267368131702213923522168882376263845663343800673454977644117708657834971917849901464387981272611328411771801136606083042533953874866140431907781601132543 rfl
  have hInt17 : (8944326658723302749058328254417619554051409335191790247083952901207681107136220663252069162599158488563785232773993071128832792580642914146925331195169407467287001447319 : Int) * 1099511627776 ≤ (1721089886421 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3868099287592134912952743867199488083873351664070117531188800225443302786617990333233236373197514239622965942113294270776026838077286234890679663284259568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS000G007082E0AtanPositive.hi) = N3.frac (1721089886421) 1099511627776 := root129_rup_cert (1721089886421 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082E0AtanValue.lo = N3.frac (1721089886419) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G007082E0AtanValue.hi = N3.frac (1721089886421) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721089886419 : Int) * 1099511627776 = (1721089886419 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082E0AtanPositive.lo) = q11EdgeS000G007082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721089886421 : Int) * 1099511627776 = (1721089886421 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082E0AtanPositive.hi) = q11EdgeS000G007082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082E0 : EV := ⟨⟨((-149908575589 : Rat) / 549755813888), ((-299817150925 : Rat) / 1099511627776)⟩, ⟨((965494005009 : Rat) / 1099511627776), ((1930988010227 : Rat) / 2199023255552)⟩, ⟨((1721089886419 : Rat) / 1099511627776), ((1721089886421 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G007082E0AtU_exact : edge q11EdgeS000G007082E0U q11EdgeS000G007082Y = q11EdgeS000G007082E0 := by
  refine q11Edge082_exact q11EdgeS000G007082E0U q11EdgeS000G007082Y q11EdgeS000G007082E0LogArgument q11EdgeS000G007082E0AtanArgument q11EdgeS000G007082E0LogValue q11EdgeS000G007082E0AtanValue q11EdgeS000G007082E0
    q11EdgeS000G007082E0LogArgument_exact q11EdgeS000G007082E0AtanArgument_exact q11EdgeS000G007082E0LogValue_exact q11EdgeS000G007082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082E0U = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge5 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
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
  have hInt17 : 0 < (5000165455763525405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000165455763525404999 rfl
  have hInt18 : (0 : Int) * 5000165455763525405000 ≤ (12031975148544318484169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031975148544318484169 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082E0LogValue.lo = N3.frac (965494005009) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G007082E0LogValue.hi = N3.frac (1930988010227) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (965494005009 : Int) * (1099511627776 : Int) = (965494005009 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E0LogValue.lo) = N3.frac (965494005009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1930988010227 : Int) * (2199023255552 : Int) = (1930988010227 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E0LogValue.hi) = N3.frac (1930988010227) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082E0AtanValue.lo = N3.frac (1721089886419) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G007082E0AtanValue.hi = N3.frac (1721089886421) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((965494005009 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134017622767 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E0LogValue.lo) - (1 : Rat)) = N3.frac (-134017622767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031975148544318484169 : Int) * (-134017622767 : Int) * (5497740059415878738979879649280000 : Int) = (-1612496706599531263792466303475623 : Int) * 5000165455763525405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1612496706599531263792466303475623) (5497740059415878738979879649280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (1721089886419 : Int) * (8590218842837310529656061952 : Int) = (177127100369995095151640625 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082E0AtanValue.lo) = N3.frac (177127100369995095151640625) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1612496706599531263792466303475623 : Int) * 8590218842837310529656061952 + (177127100369995095151640625 : Int) * 5497740059415878738979879649280000) * (5497740059415878738979879649280000 : Int) = (-1499135362362734402895416303475623 : Int) * 5497740059415878738979879649280000 * 8590218842837310529656061952 := rfl
  have hBridge57 : ((q11EdgeS000G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082E0AtanValue.lo)) = N3.frac (-1499135362362734402895416303475623) (5497740059415878738979879649280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1930988010227 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268035245325 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E0LogValue.hi) - (1 : Rat)) = N3.frac (-268035245325) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439819204753270299118390371942400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031975148544318484169 : Int) * (-268035245325 : Int) * (439819204753270299118390371942400 : Int) = (-128999736427375188861566801750397 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E0LogValue.hi) - (1 : Rat))) = N3.frac (-128999736427375188861566801750397) (439819204753270299118390371942400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (1721089886421 : Int) * (8590218842837310529656061952 : Int) = (177127100370200926470234375 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082E0AtanValue.hi) = N3.frac (177127100370200926470234375) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439819204753270299118390371942400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439819204753270299118390371942400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-128999736427375188861566801750397 : Int) * 8590218842837310529656061952 + (177127100370200926470234375 : Int) * 439819204753270299118390371942400) * (439819204753270299118390371942400 : Int) = (-119930828888420901426290801750397 : Int) * 439819204753270299118390371942400 * 8590218842837310529656061952 := rfl
  have hBridge77 : ((q11EdgeS000G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082E0AtanValue.hi)) = N3.frac (-119930828888420901426290801750397) (439819204753270299118390371942400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497740059415878738979879649280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-299817151178 : Int) * 5497740059415878738979879649280000 ≤ (-1499135362362734402895416303475623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3223509568551990984776327786135552 rfl
  have hInt80 : (-1499135362362734402895416303475623 : Int) * 1099511627776 < ((-299817151178 : Int)+1) * 5497740059415878738979879649280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2274230490863887754203551863144447 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082E0AtanValue.lo))) = N3.frac (-299817151178) 1099511627776 := root129_rdn_cert (-299817151178 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439819204753270299118390371942400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-299817150925 : Int)-1) * 439819204753270299118390371942400 < (-119930828888420901426290801750397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31947857409371372324701054435327 rfl
  have hInt84 : (-119930828888420901426290801750397 : Int) * 1099511627776 ≤ (-299817150925 : Int) * 439819204753270299118390371942400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 407871347343898926793689317507072 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082E0AtanValue.hi))) = N3.frac (-299817150925) 1099511627776 := root129_rup_cert (-299817150925 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082E0.g.lo = N3.frac (-149908575589) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-299817151178 : Int) * 549755813888 = (-149908575589 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082E0AtanValue.lo))) = q11EdgeS000G007082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082E0.g.hi = N3.frac (-299817150925) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-299817150925 : Int) * 1099511627776 = (-299817150925 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082E0AtanValue.hi))) = q11EdgeS000G007082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082E0.l.lo = N3.frac (965494005009) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (965494005009 : Int) * 1099511627776 = (965494005009 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E0LogValue.lo) = q11EdgeS000G007082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082E0.l.hi = N3.frac (1930988010227) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1930988010227 : Int) * 2199023255552 = (1930988010227 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E0LogValue.hi) = q11EdgeS000G007082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082E0.a.lo = N3.frac (1721089886419) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1721089886419 : Int) * 1099511627776 = (1721089886419 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G007082E0AtanValue.lo = q11EdgeS000G007082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082E0.a.hi = N3.frac (1721089886421) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1721089886421 : Int) * 1099511627776 = (1721089886421 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G007082E0AtanValue.hi = q11EdgeS000G007082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082E0_exact : edge (q11EdgeS000G007082X) q11EdgeS000G007082Y = q11EdgeS000G007082E0 := by
  rw [q11EdgeS000G007082E0U_exact]
  exact q11EdgeS000G007082E0AtU_exact

end Li2Lean.P0.Q11Data
end
