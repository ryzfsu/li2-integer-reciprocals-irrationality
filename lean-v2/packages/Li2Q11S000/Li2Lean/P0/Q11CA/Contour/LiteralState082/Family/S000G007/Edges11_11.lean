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
def q11EdgeS000G007082F02U : Rat := ((24532388787953131996669 : Rat) / 5000165455763525405000)
def q11EdgeS000G007082F02LogArgument : Rat := ((601842437976136058666937954504080234627095561 : Rat) / 25001654585010863733774739594080414025000000)
def q11EdgeS000G007082F02AtanArgument : Rat := ((24532388787953131996669 : Rat) / 65866021950000000000)
theorem q11EdgeS000G007082F02U_exact : q11EdgeS000G007082X + frequencyEdge 2 = q11EdgeS000G007082F02U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031975148544318484169 : Int) * 2 + (5 : Int) * 5000165455763525405000) * (5000165455763525405000 : Int) = (24532388787953131996669 : Int) * 5000165455763525405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G007082X + frequencyEdge 2) = N3.frac (24532388787953131996669) (5000165455763525405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G007082F02U = N3.frac (24532388787953131996669) (5000165455763525405000) := rfl
  have hInt9 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24532388787953131996669 : Int) * 5000165455763525405000 = (24532388787953131996669 : Int) * 5000165455763525405000 := rfl
  have hBridge12 : (q11EdgeS000G007082X + frequencyEdge 2) = q11EdgeS000G007082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G007082F02LogArgument_exact : q11EdgeS000G007082F02U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082F02LogArgument := by
  have hBridge1 : q11EdgeS000G007082F02U = N3.frac (24532388787953131996669) (5000165455763525405000) := rfl
  have hInt2 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24532388787953131996669 : Int) * (24532388787953131996669 : Int) * (25001654585010863733774739594080414025000000 : Int) = (601838099643288540785135454504080234627095561 : Int) * 5000165455763525405000 * 5000165455763525405000 := rfl
  have hBridge6 : (q11EdgeS000G007082F02U * q11EdgeS000G007082F02U) = N3.frac (601838099643288540785135454504080234627095561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F02U ^ 2) = (q11EdgeS000G007082F02U * q11EdgeS000G007082F02U) := pow_two q11EdgeS000G007082F02U
  have hBridge8 : (q11EdgeS000G007082F02U ^ 2) = N3.frac (601838099643288540785135454504080234627095561) (25001654585010863733774739594080414025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((601838099643288540785135454504080234627095561 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 25001654585010863733774739594080414025000000) * (25001654585010863733774739594080414025000000 : Int) = (601842437976136058666937954504080234627095561 : Int) * 25001654585010863733774739594080414025000000 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082F02U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (601842437976136058666937954504080234627095561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082F02LogArgument = N3.frac (601842437976136058666937954504080234627095561) (25001654585010863733774739594080414025000000) := rfl
  have hInt23 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (601842437976136058666937954504080234627095561 : Int) * 25001654585010863733774739594080414025000000 = (601842437976136058666937954504080234627095561 : Int) * 25001654585010863733774739594080414025000000 := rfl
  have hBridge26 : ((q11EdgeS000G007082F02U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082F02AtanArgument_exact : q11EdgeS000G007082F02U / q11EdgeS000G007082Y = q11EdgeS000G007082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G007082F02U = N3.frac (24532388787953131996669) (5000165455763525405000) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24532388787953131996669 : Int) * 1000033091152705081 * (65866021950000000000 : Int) = (24532388787953131996669 : Int) * 5000165455763525405000 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082F02U / q11EdgeS000G007082Y) = N3.frac (24532388787953131996669) (65866021950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082F02AtanArgument = N3.frac (24532388787953131996669) (65866021950000000000) := rfl
  have hInt10 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24532388787953131996669 : Int) * 65866021950000000000 = (24532388787953131996669 : Int) * 65866021950000000000 := rfl
  have hBridge13 : (q11EdgeS000G007082F02U / q11EdgeS000G007082Y) = q11EdgeS000G007082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082F02LogK : Int := 5
def q11EdgeS000G007082F02LogDown : Rat := ((103388900909 : Rat) / 137438953472)
def q11EdgeS000G007082F02LogUp : Rat := ((827111207273 : Rat) / 1099511627776)
def q11EdgeS000G007082F02LogY : Rat := ((-34050052563 : Rat) / 240827854381)
theorem q11EdgeS000G007082F02LogK_exact : logRed q11EdgeS000G007082F02LogArgument = q11EdgeS000G007082F02LogK := by
  have hBridge1 : q11EdgeS000G007082F02LogArgument = N3.frac (601842437976136058666937954504080234627095561) (25001654585010863733774739594080414025000000) := rfl
  have hInt2 : (25001654585010863733774739594080414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8518763386447545064189419109510020088637959 : Int) * 601842437976136058666937954504080234627095561 + (205064561131693102465259772347346978416543465 : Int) * 25001654585010863733774739594080414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082F02LogArgument.num = (601842437976136058666937954504080234627095561 : Int) ∧ q11EdgeS000G007082F02LogArgument.den = (25001654585010863733774739594080414025000000 : Nat) := N3.canonical hInt2 (-8518763386447545064189419109510020088637959) (205064561131693102465259772347346978416543465) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 601842437976136058666937954504080234627095561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (601842437976136058666937954504080234627095561 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 601842437976136058666937954504080234627095561 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001654585010863733774739594080414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001654585010863733774739594080414025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001654585010863733774739594080414025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400026473360173819740395833505286624400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (601842437976136058666937954504080234627095561 : Int) * 1 * (400026473360173819740395833505286624400000000 : Int) = (601842437976136058666937954504080234627095561 : Int) * 25001654585010863733774739594080414025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G007082F02LogArgument / pow2z (4 : Int)) = N3.frac (601842437976136058666937954504080234627095561) (400026473360173819740395833505286624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400026473360173819740395833505286624400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400026473360173819740395833505286624399999999 rfl
  have hInt41 : (4 : Int) * 400026473360173819740395833505286624400000000 < (601842437976136058666937954504080234627095561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205421420487712897039230529491094206281286682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G007082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G007082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 601842437976136058666937954504080234627095561 : Int) - (Nat.log2 25001654585010863733774739594080414025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G007082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G007082F02LogDown_exact : rdn (q11EdgeS000G007082F02LogArgument / pow2z q11EdgeS000G007082F02LogK) = q11EdgeS000G007082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G007082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G007082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F02LogArgument = N3.frac (601842437976136058666937954504080234627095561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800052946720347639480791667010573248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601842437976136058666937954504080234627095561 : Int) * 1 * (800052946720347639480791667010573248800000000 : Int) = (601842437976136058666937954504080234627095561 : Int) * 25001654585010863733774739594080414025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F02LogArgument / pow2z q11EdgeS000G007082F02LogK) = N3.frac (601842437976136058666937954504080234627095561) (800052946720347639480791667010573248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800052946720347639480791667010573248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827111207272 : Int) * 800052946720347639480791667010573248800000000 ≤ (601842437976136058666937954504080234627095561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429847849240976034944434604790615356613902336 rfl
  have hInt18 : (601842437976136058666937954504080234627095561 : Int) * 1099511627776 < ((827111207272 : Int)+1) * 800052946720347639480791667010573248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370205097479371604536357062219957892186097663 rfl
  have hBridge19 : (rdn (q11EdgeS000G007082F02LogArgument / pow2z q11EdgeS000G007082F02LogK)) = N3.frac (827111207272) 1099511627776 := root129_rdn_cert (827111207272 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082F02LogDown = N3.frac (103388900909) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827111207272 : Int) * 137438953472 = (103388900909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G007082F02LogArgument / pow2z q11EdgeS000G007082F02LogK)) = q11EdgeS000G007082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082F02LogUp_exact : rup (q11EdgeS000G007082F02LogArgument / pow2z q11EdgeS000G007082F02LogK) = q11EdgeS000G007082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G007082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G007082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F02LogArgument = N3.frac (601842437976136058666937954504080234627095561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800052946720347639480791667010573248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601842437976136058666937954504080234627095561 : Int) * 1 * (800052946720347639480791667010573248800000000 : Int) = (601842437976136058666937954504080234627095561 : Int) * 25001654585010863733774739594080414025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F02LogArgument / pow2z q11EdgeS000G007082F02LogK) = N3.frac (601842437976136058666937954504080234627095561) (800052946720347639480791667010573248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800052946720347639480791667010573248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827111207273 : Int)-1) * 800052946720347639480791667010573248800000000 < (601842437976136058666937954504080234627095561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429847849240976034944434604790615356613902335 rfl
  have hInt18 : (601842437976136058666937954504080234627095561 : Int) * 1099511627776 ≤ (827111207273 : Int) * 800052946720347639480791667010573248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 370205097479371604536357062219957892186097664 rfl
  have hBridge19 : (rup (q11EdgeS000G007082F02LogArgument / pow2z q11EdgeS000G007082F02LogK)) = N3.frac (827111207273) 1099511627776 := root129_rup_cert (827111207273 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082F02LogUp = N3.frac (827111207273) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827111207273 : Int) * 1099511627776 = (827111207273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G007082F02LogArgument / pow2z q11EdgeS000G007082F02LogK)) = q11EdgeS000G007082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082F02LogY_exact : logCoordinate q11EdgeS000G007082F02LogDown = q11EdgeS000G007082F02LogY := by
  have hBridge1 : q11EdgeS000G007082F02LogDown = N3.frac (103388900909) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((103388900909 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-34050052563 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082F02LogDown - (1 : Rat)) = N3.frac (-34050052563) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((103388900909 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (240827854381 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082F02LogDown + (1 : Rat)) = N3.frac (240827854381) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34050052563 : Int) * 137438953472 * (240827854381 : Int) = (-34050052563 : Int) * 137438953472 * (240827854381 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082F02LogDown - (1 : Rat)) / (q11EdgeS000G007082F02LogDown + (1 : Rat))) = N3.frac (-34050052563) (240827854381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082F02LogDown = ((q11EdgeS000G007082F02LogDown - (1 : Rat)) / (q11EdgeS000G007082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082F02LogDown = N3.frac (-34050052563) (240827854381) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082F02LogY = N3.frac (-34050052563) (240827854381) := rfl
  have hInt23 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34050052563 : Int) * 240827854381 = (-34050052563 : Int) * 240827854381 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082F02LogDown = q11EdgeS000G007082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082F02LogH0 : Rat := ((254359044507859668217300241832673614967710169594166127000105635289987954201355308949026427646677970003299554765816172 : Rat) / 252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385)
def q11EdgeS000G007082F02LogH1 : Rat := ((4409274755516891594078638678765642459063800729970366461943044742176937755279668057856870725569 : Rat) / 13068800113041016010941553569699234557878576149721257078828847107085393545639155284141302928355)
def q11EdgeS000G007082F02LogH2 : Rat := ((15240001498806879002347963071406077453836564742244138782184701028495712 : Rat) / 75110564843355692050375701652509552837124746116294625927903216409928185)
def q11EdgeS000G007082F02LogH3 : Rat := ((37586232120089161103746592492855395929311264935 : Rat) / 259010631532653273420619683570867224240876037917)
def q11EdgeS000G007082F02LogH4 : Rat := ((648413264619205115645492 : Rat) / 5741807489129857948422939)
def q11EdgeS000G007082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082F02LogP1 : Rat := ((1159406079543062868969 : Rat) / 57998055445756140893161)
def q11EdgeS000G007082F02LogP2 : Rat := ((1344222457281415024418595404754841263122961 : Rat) / 3363774435489003550917138747673600314816571921)
def q11EdgeS000G007082F02LogP3 : Rat := ((1558499689230387697216657240278972076844203388323658021278297209 : Rat) / 195092376216508291039936887409115721654869470431934093319229133532281)
def q11EdgeS000G007082F02LogP4 : Rat := ((1806934014659685640200553038905443058646229106308100153087565655455555242094605407521 : Rat) / 11314978452849364511637708718354315634526905757334421713271729097043630775445156090165630241)
def q11EdgeS000G007082F02LogP5 : Rat := ((2094970281929593417516289960419858002231232919218836264115504005026311770336646999026883489685335670115849 : Rat) / 656246747675893479092414166407094480975465825276121586902382159282199000385305910493237049304275610543854211681801)
def q11EdgeS000G007082F02LogP6 : Rat := ((2428921281331215029976251440217546644302186552698520848370223141512375849640559073480548752617255472155270872906976114537189681 : Rat) / 38061035257803609892237436598411755876415354322238884683378064822794198951108742278872456277378144120394714326930599608036893568069062961)
theorem q11EdgeS000G007082F02LogH6_exact : hsum (q11EdgeS000G007082F02LogY ^ 2) 6 0 = q11EdgeS000G007082F02LogH6 := by
  have hBridge1 : q11EdgeS000G007082F02LogY = N3.frac (-34050052563) (240827854381) := rfl
  have hInt2 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34050052563 : Int) * (-34050052563 : Int) * (57998055445756140893161 : Int) = (1159406079543062868969 : Int) * 240827854381 * 240827854381 := rfl
  have hBridge6 : (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) = N3.frac (1159406079543062868969) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F02LogY ^ 2) = (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) := pow_two q11EdgeS000G007082F02LogY
  have hBridge8 : (q11EdgeS000G007082F02LogY ^ 2) = N3.frac (1159406079543062868969) (57998055445756140893161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082F02LogH5_exact : hsum (q11EdgeS000G007082F02LogY ^ 2) 5 1 = q11EdgeS000G007082F02LogH5 := by
  have hBridge1 : q11EdgeS000G007082F02LogY = N3.frac (-34050052563) (240827854381) := rfl
  have hInt2 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34050052563 : Int) * (-34050052563 : Int) * (57998055445756140893161 : Int) = (1159406079543062868969 : Int) * 240827854381 * 240827854381 := rfl
  have hBridge6 : (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) = N3.frac (1159406079543062868969) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F02LogY ^ 2) = (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) := pow_two q11EdgeS000G007082F02LogY
  have hBridge8 : (q11EdgeS000G007082F02LogY ^ 2) = N3.frac (1159406079543062868969) (57998055445756140893161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159406079543062868969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57998055445756140893161 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH6)) = q11EdgeS000G007082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F02LogY ^ 2) 5 0 q11EdgeS000G007082F02LogH6 q11EdgeS000G007082F02LogH5 q11EdgeS000G007082F02LogH6_exact hBridge32
theorem q11EdgeS000G007082F02LogH4_exact : hsum (q11EdgeS000G007082F02LogY ^ 2) 4 2 = q11EdgeS000G007082F02LogH4 := by
  have hBridge1 : q11EdgeS000G007082F02LogY = N3.frac (-34050052563) (240827854381) := rfl
  have hInt2 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34050052563 : Int) * (-34050052563 : Int) * (57998055445756140893161 : Int) = (1159406079543062868969 : Int) * 240827854381 * 240827854381 := rfl
  have hBridge6 : (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) = N3.frac (1159406079543062868969) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F02LogY ^ 2) = (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) := pow_two q11EdgeS000G007082F02LogY
  have hBridge8 : (q11EdgeS000G007082F02LogY ^ 2) = N3.frac (1159406079543062868969) (57998055445756140893161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F02LogH4 = N3.frac (648413264619205115645492) (5741807489129857948422939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637978609903317549824771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159406079543062868969 : Int) * (1 : Int) * (637978609903317549824771 : Int) = (1159406079543062868969 : Int) * 57998055445756140893161 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH5) = N3.frac (1159406079543062868969) (637978609903317549824771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (637978609903317549824771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5741807489129857948422939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 637978609903317549824771 + (1159406079543062868969 : Int) * 9) * (5741807489129857948422939 : Int) = (648413264619205115645492 : Int) * 9 * 637978609903317549824771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH5)) = N3.frac (648413264619205115645492) (5741807489129857948422939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5741807489129857948422939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5741807489129857948422939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (648413264619205115645492 : Int) * 5741807489129857948422939 = (648413264619205115645492 : Int) * 5741807489129857948422939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH5)) = q11EdgeS000G007082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F02LogY ^ 2) 4 1 q11EdgeS000G007082F02LogH5 q11EdgeS000G007082F02LogH4 q11EdgeS000G007082F02LogH5_exact hBridge32
theorem q11EdgeS000G007082F02LogH3_exact : hsum (q11EdgeS000G007082F02LogY ^ 2) 3 3 = q11EdgeS000G007082F02LogH3 := by
  have hBridge1 : q11EdgeS000G007082F02LogY = N3.frac (-34050052563) (240827854381) := rfl
  have hInt2 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34050052563 : Int) * (-34050052563 : Int) * (57998055445756140893161 : Int) = (1159406079543062868969 : Int) * 240827854381 * 240827854381 := rfl
  have hBridge6 : (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) = N3.frac (1159406079543062868969) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F02LogY ^ 2) = (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) := pow_two q11EdgeS000G007082F02LogY
  have hBridge8 : (q11EdgeS000G007082F02LogY ^ 2) = N3.frac (1159406079543062868969) (57998055445756140893161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F02LogH3 = N3.frac (37586232120089161103746592492855395929311264935) (259010631532653273420619683570867224240876037917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F02LogH4 = N3.frac (648413264619205115645492) (5741807489129857948422939) := rfl
  have hInt19 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5741807489129857948422939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37001518790379039060088526224409603462982291131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159406079543062868969 : Int) * (648413264619205115645492 : Int) * (37001518790379039060088526224409603462982291131 : Int) = (83530475672874577665438038349398923761281972 : Int) * 57998055445756140893161 * 5741807489129857948422939 := rfl
  have hBridge23 : ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH4) = N3.frac (83530475672874577665438038349398923761281972) (37001518790379039060088526224409603462982291131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37001518790379039060088526224409603462982291131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259010631532653273420619683570867224240876037917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37001518790379039060088526224409603462982291131 + (83530475672874577665438038349398923761281972 : Int) * 7) * (259010631532653273420619683570867224240876037917 : Int) = (37586232120089161103746592492855395929311264935 : Int) * 7 * 37001518790379039060088526224409603462982291131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH4)) = N3.frac (37586232120089161103746592492855395929311264935) (259010631532653273420619683570867224240876037917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259010631532653273420619683570867224240876037917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259010631532653273420619683570867224240876037917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37586232120089161103746592492855395929311264935 : Int) * 259010631532653273420619683570867224240876037917 = (37586232120089161103746592492855395929311264935 : Int) * 259010631532653273420619683570867224240876037917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH4)) = q11EdgeS000G007082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F02LogY ^ 2) 3 2 q11EdgeS000G007082F02LogH4 q11EdgeS000G007082F02LogH3 q11EdgeS000G007082F02LogH4_exact hBridge32
theorem q11EdgeS000G007082F02LogH2_exact : hsum (q11EdgeS000G007082F02LogY ^ 2) 2 4 = q11EdgeS000G007082F02LogH2 := by
  have hBridge1 : q11EdgeS000G007082F02LogY = N3.frac (-34050052563) (240827854381) := rfl
  have hInt2 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34050052563 : Int) * (-34050052563 : Int) * (57998055445756140893161 : Int) = (1159406079543062868969 : Int) * 240827854381 * 240827854381 := rfl
  have hBridge6 : (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) = N3.frac (1159406079543062868969) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F02LogY ^ 2) = (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) := pow_two q11EdgeS000G007082F02LogY
  have hBridge8 : (q11EdgeS000G007082F02LogY ^ 2) = N3.frac (1159406079543062868969) (57998055445756140893161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F02LogH2 = N3.frac (15240001498806879002347963071406077453836564742244138782184701028495712) (75110564843355692050375701652509552837124746116294625927903216409928185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F02LogH3 = N3.frac (37586232120089161103746592492855395929311264935) (259010631532653273420619683570867224240876037917) := rfl
  have hInt19 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (259010631532653273420619683570867224240876037917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15022112968671138410075140330501910567424949223258925185580643281985637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159406079543062868969 : Int) * (37586232120089161103746592492855395929311264935 : Int) * (15022112968671138410075140330501910567424949223258925185580643281985637 : Int) = (43577706027148118454564548180833377282323103797042719320811549302015 : Int) * 57998055445756140893161 * 259010631532653273420619683570867224240876037917 := rfl
  have hBridge23 : ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH3) = N3.frac (43577706027148118454564548180833377282323103797042719320811549302015) (15022112968671138410075140330501910567424949223258925185580643281985637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15022112968671138410075140330501910567424949223258925185580643281985637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75110564843355692050375701652509552837124746116294625927903216409928185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15022112968671138410075140330501910567424949223258925185580643281985637 + (43577706027148118454564548180833377282323103797042719320811549302015 : Int) * 5) * (75110564843355692050375701652509552837124746116294625927903216409928185 : Int) = (15240001498806879002347963071406077453836564742244138782184701028495712 : Int) * 5 * 15022112968671138410075140330501910567424949223258925185580643281985637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH3)) = N3.frac (15240001498806879002347963071406077453836564742244138782184701028495712) (75110564843355692050375701652509552837124746116294625927903216409928185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75110564843355692050375701652509552837124746116294625927903216409928185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75110564843355692050375701652509552837124746116294625927903216409928185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15240001498806879002347963071406077453836564742244138782184701028495712 : Int) * 75110564843355692050375701652509552837124746116294625927903216409928185 = (15240001498806879002347963071406077453836564742244138782184701028495712 : Int) * 75110564843355692050375701652509552837124746116294625927903216409928185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH3)) = q11EdgeS000G007082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F02LogY ^ 2) 2 3 q11EdgeS000G007082F02LogH3 q11EdgeS000G007082F02LogH2 q11EdgeS000G007082F02LogH3_exact hBridge32
theorem q11EdgeS000G007082F02LogH1_exact : hsum (q11EdgeS000G007082F02LogY ^ 2) 1 5 = q11EdgeS000G007082F02LogH1 := by
  have hBridge1 : q11EdgeS000G007082F02LogY = N3.frac (-34050052563) (240827854381) := rfl
  have hInt2 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34050052563 : Int) * (-34050052563 : Int) * (57998055445756140893161 : Int) = (1159406079543062868969 : Int) * 240827854381 * 240827854381 := rfl
  have hBridge6 : (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) = N3.frac (1159406079543062868969) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F02LogY ^ 2) = (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) := pow_two q11EdgeS000G007082F02LogY
  have hBridge8 : (q11EdgeS000G007082F02LogY ^ 2) = N3.frac (1159406079543062868969) (57998055445756140893161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F02LogH1 = N3.frac (4409274755516891594078638678765642459063800729970366461943044742176937755279668057856870725569) (13068800113041016010941553569699234557878576149721257078828847107085393545639155284141302928355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F02LogH2 = N3.frac (15240001498806879002347963071406077453836564742244138782184701028495712) (75110564843355692050375701652509552837124746116294625927903216409928185) := rfl
  have hInt19 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75110564843355692050375701652509552837124746116294625927903216409928185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4356266704347005336980517856566411519292858716573752359609615702361797848546385094713767642785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159406079543062868969 : Int) * (15240001498806879002347963071406077453836564742244138782184701028495712 : Int) * (4356266704347005336980517856566411519292858716573752359609615702361797848546385094713767642785 : Int) = (17669350389962085699373607399743646590314004465538034111143013271713302244427654381034360928 : Int) * 57998055445756140893161 * 75110564843355692050375701652509552837124746116294625927903216409928185 := rfl
  have hBridge23 : ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH2) = N3.frac (17669350389962085699373607399743646590314004465538034111143013271713302244427654381034360928) (4356266704347005336980517856566411519292858716573752359609615702361797848546385094713767642785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4356266704347005336980517856566411519292858716573752359609615702361797848546385094713767642785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13068800113041016010941553569699234557878576149721257078828847107085393545639155284141302928355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4356266704347005336980517856566411519292858716573752359609615702361797848546385094713767642785 + (17669350389962085699373607399743646590314004465538034111143013271713302244427654381034360928 : Int) * 3) * (13068800113041016010941553569699234557878576149721257078828847107085393545639155284141302928355 : Int) = (4409274755516891594078638678765642459063800729970366461943044742176937755279668057856870725569 : Int) * 3 * 4356266704347005336980517856566411519292858716573752359609615702361797848546385094713767642785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH2)) = N3.frac (4409274755516891594078638678765642459063800729970366461943044742176937755279668057856870725569) (13068800113041016010941553569699234557878576149721257078828847107085393545639155284141302928355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13068800113041016010941553569699234557878576149721257078828847107085393545639155284141302928355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13068800113041016010941553569699234557878576149721257078828847107085393545639155284141302928355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4409274755516891594078638678765642459063800729970366461943044742176937755279668057856870725569 : Int) * 13068800113041016010941553569699234557878576149721257078828847107085393545639155284141302928355 = (4409274755516891594078638678765642459063800729970366461943044742176937755279668057856870725569 : Int) * 13068800113041016010941553569699234557878576149721257078828847107085393545639155284141302928355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH2)) = q11EdgeS000G007082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F02LogY ^ 2) 1 4 q11EdgeS000G007082F02LogH2 q11EdgeS000G007082F02LogH1 q11EdgeS000G007082F02LogH2_exact hBridge32
theorem q11EdgeS000G007082F02LogH0_exact : hsum (q11EdgeS000G007082F02LogY ^ 2) 0 6 = q11EdgeS000G007082F02LogH0 := by
  have hBridge1 : q11EdgeS000G007082F02LogY = N3.frac (-34050052563) (240827854381) := rfl
  have hInt2 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34050052563 : Int) * (-34050052563 : Int) * (57998055445756140893161 : Int) = (1159406079543062868969 : Int) * 240827854381 * 240827854381 := rfl
  have hBridge6 : (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) = N3.frac (1159406079543062868969) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F02LogY ^ 2) = (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) := pow_two q11EdgeS000G007082F02LogY
  have hBridge8 : (q11EdgeS000G007082F02LogY ^ 2) = N3.frac (1159406079543062868969) (57998055445756140893161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F02LogH0 = N3.frac (254359044507859668217300241832673614967710169594166127000105635289987954201355308949026427646677970003299554765816172) (252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F02LogH1 = N3.frac (4409274755516891594078638678765642459063800729970366461943044742176937755279668057856870725569) (13068800113041016010941553569699234557878576149721257078828847107085393545639155284141302928355) := rfl
  have hInt19 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13068800113041016010941553569699234557878576149721257078828847107085393545639155284141302928355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159406079543062868969 : Int) * (4409274755516891594078638678765642459063800729970366461943044742176937755279668057856870725569 : Int) * (252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385 : Int) = (1704046652640678766720787765942239792155826862859316042688503966341339053012533409130163664531859943915683268322787 : Int) * 57998055445756140893161 * 13068800113041016010941553569699234557878576149721257078828847107085393545639155284141302928355 := rfl
  have hBridge23 : ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH1) = N3.frac (1704046652640678766720787765942239792155826862859316042688503966341339053012533409130163664531859943915683268322787) (252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385 + (1704046652640678766720787765942239792155826862859316042688503966341339053012533409130163664531859943915683268322787 : Int) * 1) * (252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385 : Int) = (254359044507859668217300241832673614967710169594166127000105635289987954201355308949026427646677970003299554765816172 : Int) * 1 * 252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH1)) = N3.frac (254359044507859668217300241832673614967710169594166127000105635289987954201355308949026427646677970003299554765816172) (252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (254359044507859668217300241832673614967710169594166127000105635289987954201355308949026427646677970003299554765816172 : Int) * 252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385 = (254359044507859668217300241832673614967710169594166127000105635289987954201355308949026427646677970003299554765816172 : Int) * 252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082F02LogY ^ 2) * q11EdgeS000G007082F02LogH1)) = q11EdgeS000G007082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F02LogY ^ 2) 0 5 q11EdgeS000G007082F02LogH1 q11EdgeS000G007082F02LogH0 q11EdgeS000G007082F02LogH1_exact hBridge32
theorem q11EdgeS000G007082F02LogP0_exact : (q11EdgeS000G007082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082F02LogP0 := by
  have hBridge1 : q11EdgeS000G007082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082F02LogP1_exact : (q11EdgeS000G007082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082F02LogP1 := by
  have hBridge1 : q11EdgeS000G007082F02LogP1 = N3.frac (1159406079543062868969) (57998055445756140893161) := rfl
  have hBridge2 : q11EdgeS000G007082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082F02LogY = N3.frac (-34050052563) (240827854381) := rfl
  have hInt4 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34050052563 : Int) * (-34050052563 : Int) * (57998055445756140893161 : Int) = (1159406079543062868969 : Int) * 240827854381 * 240827854381 := rfl
  have hBridge8 : (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) = N3.frac (1159406079543062868969) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F02LogY ^ 2) = (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) := pow_two q11EdgeS000G007082F02LogY
  have hBridge10 : (q11EdgeS000G007082F02LogY ^ 2) = N3.frac (1159406079543062868969) (57998055445756140893161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1159406079543062868969 : Int) * (57998055445756140893161 : Int) = (1159406079543062868969 : Int) * 1 * 57998055445756140893161 := rfl
  have hBridge15 : (q11EdgeS000G007082F02LogP0 * (q11EdgeS000G007082F02LogY ^ 2)) = N3.frac (1159406079543062868969) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1159406079543062868969 : Int) * 57998055445756140893161 = (1159406079543062868969 : Int) * 57998055445756140893161 := rfl
  have hBridge19 : (q11EdgeS000G007082F02LogP0 * (q11EdgeS000G007082F02LogY ^ 2)) = q11EdgeS000G007082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F02LogY ^ 2) 0 q11EdgeS000G007082F02LogP0 q11EdgeS000G007082F02LogP1 q11EdgeS000G007082F02LogP0_exact hBridge19
theorem q11EdgeS000G007082F02LogP2_exact : (q11EdgeS000G007082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082F02LogP2 := by
  have hBridge1 : q11EdgeS000G007082F02LogP2 = N3.frac (1344222457281415024418595404754841263122961) (3363774435489003550917138747673600314816571921) := rfl
  have hBridge2 : q11EdgeS000G007082F02LogP1 = N3.frac (1159406079543062868969) (57998055445756140893161) := rfl
  have hBridge3 : q11EdgeS000G007082F02LogY = N3.frac (-34050052563) (240827854381) := rfl
  have hInt4 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34050052563 : Int) * (-34050052563 : Int) * (57998055445756140893161 : Int) = (1159406079543062868969 : Int) * 240827854381 * 240827854381 := rfl
  have hBridge8 : (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) = N3.frac (1159406079543062868969) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F02LogY ^ 2) = (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) := pow_two q11EdgeS000G007082F02LogY
  have hBridge10 : (q11EdgeS000G007082F02LogY ^ 2) = N3.frac (1159406079543062868969) (57998055445756140893161) := hBridge9.trans hBridge8
  have hInt11 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3363774435489003550917138747673600314816571921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1159406079543062868969 : Int) * (1159406079543062868969 : Int) * (3363774435489003550917138747673600314816571921 : Int) = (1344222457281415024418595404754841263122961 : Int) * 57998055445756140893161 * 57998055445756140893161 := rfl
  have hBridge15 : (q11EdgeS000G007082F02LogP1 * (q11EdgeS000G007082F02LogY ^ 2)) = N3.frac (1344222457281415024418595404754841263122961) (3363774435489003550917138747673600314816571921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3363774435489003550917138747673600314816571921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3363774435489003550917138747673600314816571921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1344222457281415024418595404754841263122961 : Int) * 3363774435489003550917138747673600314816571921 = (1344222457281415024418595404754841263122961 : Int) * 3363774435489003550917138747673600314816571921 := rfl
  have hBridge19 : (q11EdgeS000G007082F02LogP1 * (q11EdgeS000G007082F02LogY ^ 2)) = q11EdgeS000G007082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F02LogY ^ 2) 1 q11EdgeS000G007082F02LogP1 q11EdgeS000G007082F02LogP2 q11EdgeS000G007082F02LogP1_exact hBridge19
theorem q11EdgeS000G007082F02LogP3_exact : (q11EdgeS000G007082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082F02LogP3 := by
  have hBridge1 : q11EdgeS000G007082F02LogP3 = N3.frac (1558499689230387697216657240278972076844203388323658021278297209) (195092376216508291039936887409115721654869470431934093319229133532281) := rfl
  have hBridge2 : q11EdgeS000G007082F02LogP2 = N3.frac (1344222457281415024418595404754841263122961) (3363774435489003550917138747673600314816571921) := rfl
  have hBridge3 : q11EdgeS000G007082F02LogY = N3.frac (-34050052563) (240827854381) := rfl
  have hInt4 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34050052563 : Int) * (-34050052563 : Int) * (57998055445756140893161 : Int) = (1159406079543062868969 : Int) * 240827854381 * 240827854381 := rfl
  have hBridge8 : (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) = N3.frac (1159406079543062868969) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F02LogY ^ 2) = (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) := pow_two q11EdgeS000G007082F02LogY
  have hBridge10 : (q11EdgeS000G007082F02LogY ^ 2) = N3.frac (1159406079543062868969) (57998055445756140893161) := hBridge9.trans hBridge8
  have hInt11 : (3363774435489003550917138747673600314816571921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195092376216508291039936887409115721654869470431934093319229133532281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1344222457281415024418595404754841263122961 : Int) * (1159406079543062868969 : Int) * (195092376216508291039936887409115721654869470431934093319229133532281 : Int) = (1558499689230387697216657240278972076844203388323658021278297209 : Int) * 3363774435489003550917138747673600314816571921 * 57998055445756140893161 := rfl
  have hBridge15 : (q11EdgeS000G007082F02LogP2 * (q11EdgeS000G007082F02LogY ^ 2)) = N3.frac (1558499689230387697216657240278972076844203388323658021278297209) (195092376216508291039936887409115721654869470431934093319229133532281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (195092376216508291039936887409115721654869470431934093319229133532281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (195092376216508291039936887409115721654869470431934093319229133532281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1558499689230387697216657240278972076844203388323658021278297209 : Int) * 195092376216508291039936887409115721654869470431934093319229133532281 = (1558499689230387697216657240278972076844203388323658021278297209 : Int) * 195092376216508291039936887409115721654869470431934093319229133532281 := rfl
  have hBridge19 : (q11EdgeS000G007082F02LogP2 * (q11EdgeS000G007082F02LogY ^ 2)) = q11EdgeS000G007082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F02LogY ^ 2) 2 q11EdgeS000G007082F02LogP2 q11EdgeS000G007082F02LogP3 q11EdgeS000G007082F02LogP2_exact hBridge19
theorem q11EdgeS000G007082F02LogP4_exact : (q11EdgeS000G007082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082F02LogP4 := by
  have hBridge1 : q11EdgeS000G007082F02LogP4 = N3.frac (1806934014659685640200553038905443058646229106308100153087565655455555242094605407521) (11314978452849364511637708718354315634526905757334421713271729097043630775445156090165630241) := rfl
  have hBridge2 : q11EdgeS000G007082F02LogP3 = N3.frac (1558499689230387697216657240278972076844203388323658021278297209) (195092376216508291039936887409115721654869470431934093319229133532281) := rfl
  have hBridge3 : q11EdgeS000G007082F02LogY = N3.frac (-34050052563) (240827854381) := rfl
  have hInt4 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34050052563 : Int) * (-34050052563 : Int) * (57998055445756140893161 : Int) = (1159406079543062868969 : Int) * 240827854381 * 240827854381 := rfl
  have hBridge8 : (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) = N3.frac (1159406079543062868969) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F02LogY ^ 2) = (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) := pow_two q11EdgeS000G007082F02LogY
  have hBridge10 : (q11EdgeS000G007082F02LogY ^ 2) = N3.frac (1159406079543062868969) (57998055445756140893161) := hBridge9.trans hBridge8
  have hInt11 : (195092376216508291039936887409115721654869470431934093319229133532281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11314978452849364511637708718354315634526905757334421713271729097043630775445156090165630241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1558499689230387697216657240278972076844203388323658021278297209 : Int) * (1159406079543062868969 : Int) * (11314978452849364511637708718354315634526905757334421713271729097043630775445156090165630241 : Int) = (1806934014659685640200553038905443058646229106308100153087565655455555242094605407521 : Int) * 195092376216508291039936887409115721654869470431934093319229133532281 * 57998055445756140893161 := rfl
  have hBridge15 : (q11EdgeS000G007082F02LogP3 * (q11EdgeS000G007082F02LogY ^ 2)) = N3.frac (1806934014659685640200553038905443058646229106308100153087565655455555242094605407521) (11314978452849364511637708718354315634526905757334421713271729097043630775445156090165630241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11314978452849364511637708718354315634526905757334421713271729097043630775445156090165630241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11314978452849364511637708718354315634526905757334421713271729097043630775445156090165630241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1806934014659685640200553038905443058646229106308100153087565655455555242094605407521 : Int) * 11314978452849364511637708718354315634526905757334421713271729097043630775445156090165630241 = (1806934014659685640200553038905443058646229106308100153087565655455555242094605407521 : Int) * 11314978452849364511637708718354315634526905757334421713271729097043630775445156090165630241 := rfl
  have hBridge19 : (q11EdgeS000G007082F02LogP3 * (q11EdgeS000G007082F02LogY ^ 2)) = q11EdgeS000G007082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F02LogY ^ 2) 3 q11EdgeS000G007082F02LogP3 q11EdgeS000G007082F02LogP4 q11EdgeS000G007082F02LogP3_exact hBridge19
theorem q11EdgeS000G007082F02LogP5_exact : (q11EdgeS000G007082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082F02LogP5 := by
  have hBridge1 : q11EdgeS000G007082F02LogP5 = N3.frac (2094970281929593417516289960419858002231232919218836264115504005026311770336646999026883489685335670115849) (656246747675893479092414166407094480975465825276121586902382159282199000385305910493237049304275610543854211681801) := rfl
  have hBridge2 : q11EdgeS000G007082F02LogP4 = N3.frac (1806934014659685640200553038905443058646229106308100153087565655455555242094605407521) (11314978452849364511637708718354315634526905757334421713271729097043630775445156090165630241) := rfl
  have hBridge3 : q11EdgeS000G007082F02LogY = N3.frac (-34050052563) (240827854381) := rfl
  have hInt4 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34050052563 : Int) * (-34050052563 : Int) * (57998055445756140893161 : Int) = (1159406079543062868969 : Int) * 240827854381 * 240827854381 := rfl
  have hBridge8 : (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) = N3.frac (1159406079543062868969) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F02LogY ^ 2) = (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) := pow_two q11EdgeS000G007082F02LogY
  have hBridge10 : (q11EdgeS000G007082F02LogY ^ 2) = N3.frac (1159406079543062868969) (57998055445756140893161) := hBridge9.trans hBridge8
  have hInt11 : (11314978452849364511637708718354315634526905757334421713271729097043630775445156090165630241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (656246747675893479092414166407094480975465825276121586902382159282199000385305910493237049304275610543854211681801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1806934014659685640200553038905443058646229106308100153087565655455555242094605407521 : Int) * (1159406079543062868969 : Int) * (656246747675893479092414166407094480975465825276121586902382159282199000385305910493237049304275610543854211681801 : Int) = (2094970281929593417516289960419858002231232919218836264115504005026311770336646999026883489685335670115849 : Int) * 11314978452849364511637708718354315634526905757334421713271729097043630775445156090165630241 * 57998055445756140893161 := rfl
  have hBridge15 : (q11EdgeS000G007082F02LogP4 * (q11EdgeS000G007082F02LogY ^ 2)) = N3.frac (2094970281929593417516289960419858002231232919218836264115504005026311770336646999026883489685335670115849) (656246747675893479092414166407094480975465825276121586902382159282199000385305910493237049304275610543854211681801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (656246747675893479092414166407094480975465825276121586902382159282199000385305910493237049304275610543854211681801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (656246747675893479092414166407094480975465825276121586902382159282199000385305910493237049304275610543854211681801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2094970281929593417516289960419858002231232919218836264115504005026311770336646999026883489685335670115849 : Int) * 656246747675893479092414166407094480975465825276121586902382159282199000385305910493237049304275610543854211681801 = (2094970281929593417516289960419858002231232919218836264115504005026311770336646999026883489685335670115849 : Int) * 656246747675893479092414166407094480975465825276121586902382159282199000385305910493237049304275610543854211681801 := rfl
  have hBridge19 : (q11EdgeS000G007082F02LogP4 * (q11EdgeS000G007082F02LogY ^ 2)) = q11EdgeS000G007082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F02LogY ^ 2) 4 q11EdgeS000G007082F02LogP4 q11EdgeS000G007082F02LogP5 q11EdgeS000G007082F02LogP4_exact hBridge19
theorem q11EdgeS000G007082F02LogP6_exact : (q11EdgeS000G007082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082F02LogP6 := by
  have hBridge1 : q11EdgeS000G007082F02LogP6 = N3.frac (2428921281331215029976251440217546644302186552698520848370223141512375849640559073480548752617255472155270872906976114537189681) (38061035257803609892237436598411755876415354322238884683378064822794198951108742278872456277378144120394714326930599608036893568069062961) := rfl
  have hBridge2 : q11EdgeS000G007082F02LogP5 = N3.frac (2094970281929593417516289960419858002231232919218836264115504005026311770336646999026883489685335670115849) (656246747675893479092414166407094480975465825276121586902382159282199000385305910493237049304275610543854211681801) := rfl
  have hBridge3 : q11EdgeS000G007082F02LogY = N3.frac (-34050052563) (240827854381) := rfl
  have hInt4 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34050052563 : Int) * (-34050052563 : Int) * (57998055445756140893161 : Int) = (1159406079543062868969 : Int) * 240827854381 * 240827854381 := rfl
  have hBridge8 : (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) = N3.frac (1159406079543062868969) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F02LogY ^ 2) = (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) := pow_two q11EdgeS000G007082F02LogY
  have hBridge10 : (q11EdgeS000G007082F02LogY ^ 2) = N3.frac (1159406079543062868969) (57998055445756140893161) := hBridge9.trans hBridge8
  have hInt11 : (656246747675893479092414166407094480975465825276121586902382159282199000385305910493237049304275610543854211681801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38061035257803609892237436598411755876415354322238884683378064822794198951108742278872456277378144120394714326930599608036893568069062961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2094970281929593417516289960419858002231232919218836264115504005026311770336646999026883489685335670115849 : Int) * (1159406079543062868969 : Int) * (38061035257803609892237436598411755876415354322238884683378064822794198951108742278872456277378144120394714326930599608036893568069062961 : Int) = (2428921281331215029976251440217546644302186552698520848370223141512375849640559073480548752617255472155270872906976114537189681 : Int) * 656246747675893479092414166407094480975465825276121586902382159282199000385305910493237049304275610543854211681801 * 57998055445756140893161 := rfl
  have hBridge15 : (q11EdgeS000G007082F02LogP5 * (q11EdgeS000G007082F02LogY ^ 2)) = N3.frac (2428921281331215029976251440217546644302186552698520848370223141512375849640559073480548752617255472155270872906976114537189681) (38061035257803609892237436598411755876415354322238884683378064822794198951108742278872456277378144120394714326930599608036893568069062961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38061035257803609892237436598411755876415354322238884683378064822794198951108742278872456277378144120394714326930599608036893568069062961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38061035257803609892237436598411755876415354322238884683378064822794198951108742278872456277378144120394714326930599608036893568069062961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2428921281331215029976251440217546644302186552698520848370223141512375849640559073480548752617255472155270872906976114537189681 : Int) * 38061035257803609892237436598411755876415354322238884683378064822794198951108742278872456277378144120394714326930599608036893568069062961 = (2428921281331215029976251440217546644302186552698520848370223141512375849640559073480548752617255472155270872906976114537189681 : Int) * 38061035257803609892237436598411755876415354322238884683378064822794198951108742278872456277378144120394714326930599608036893568069062961 := rfl
  have hBridge19 : (q11EdgeS000G007082F02LogP5 * (q11EdgeS000G007082F02LogY ^ 2)) = q11EdgeS000G007082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F02LogY ^ 2) 5 q11EdgeS000G007082F02LogP5 q11EdgeS000G007082F02LogP6 q11EdgeS000G007082F02LogP5_exact hBridge19
def q11EdgeS000G007082F02LogPositive : QI := ⟨((1748802751581 : Rat) / 549755813888), ((3497605503205 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082F02LogPositive_exact : logPos q11EdgeS000G007082F02LogArgument q11EdgeS000G007082F02LogK = q11EdgeS000G007082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082F02LogArgument q11EdgeS000G007082F02LogK q11EdgeS000G007082F02LogDown q11EdgeS000G007082F02LogUp q11EdgeS000G007082F02LogY q11EdgeS000G007082F02LogH0 q11EdgeS000G007082F02LogP6 q11EdgeS000G007082F02LogPositive
    q11EdgeS000G007082F02LogDown_exact q11EdgeS000G007082F02LogUp_exact q11EdgeS000G007082F02LogY_exact q11EdgeS000G007082F02LogH0_exact q11EdgeS000G007082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F02LogDown = N3.frac (103388900909) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G007082F02LogUp = N3.frac (827111207273) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082F02LogY = N3.frac (-34050052563) (240827854381) := rfl
  have hBridge7 : q11EdgeS000G007082F02LogH0 = N3.frac (254359044507859668217300241832673614967710169594166127000105635289987954201355308949026427646677970003299554765816172) (252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385) := rfl
  have hBridge8 : q11EdgeS000G007082F02LogP6 = N3.frac (2428921281331215029976251440217546644302186552698520848370223141512375849640559073480548752617255472155270872906976114537189681) (38061035257803609892237436598411755876415354322238884683378064822794198951108742278872456277378144120394714326930599608036893568069062961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (103388900909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103388900908 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (240827854381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240827854380 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34050052563 : Int) * 1 < (0 : Int) * 240827854381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34050052562 rfl
  have hBridge16 : q11EdgeS000G007082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G007082F02LogY) = N3.frac (34050052563) (240827854381) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34050052563) (240827854381))
  have hInt18 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60846361032108546112270123960053261877422279562247322479086348094285920814848642661195506118138218577246898267578353329290769685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34050052563 : Int) * (254359044507859668217300241832673614967710169594166127000105635289987954201355308949026427646677970003299554765816172 : Int) * (60846361032108546112270123960053261877422279562247322479086348094285920814848642661195506118138218577246898267578353329290769685 : Int) = (-8660938835367078169426813740355148040473754822431001002507730388176597588192984955553454149045501270946487123210537812195448836 : Int) * 240827854381 * 252654997855218989450579454066731375175554342731306810957417131323646615148342775539896263982146110059383871497493385 := rfl
  have hBridge22 : (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogH0) = N3.frac (-8660938835367078169426813740355148040473754822431001002507730388176597588192984955553454149045501270946487123210537812195448836) (60846361032108546112270123960053261877422279562247322479086348094285920814848642661195506118138218577246898267578353329290769685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60846361032108546112270123960053261877422279562247322479086348094285920814848642661195506118138218577246898267578353329290769685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60846361032108546112270123960053261877422279562247322479086348094285920814848642661195506118138218577246898267578353329290769685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8660938835367078169426813740355148040473754822431001002507730388176597588192984955553454149045501270946487123210537812195448836 : Int) * (60846361032108546112270123960053261877422279562247322479086348094285920814848642661195506118138218577246898267578353329290769685 : Int) = (-17321877670734156338853627480710296080947509644862002005015460776353195176385969911106908298091002541892974246421075624390897672 : Int) * 1 * 60846361032108546112270123960053261877422279562247322479086348094285920814848642661195506118138218577246898267578353329290769685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogH0)) = N3.frac (-17321877670734156338853627480710296080947509644862002005015460776353195176385969911106908298091002541892974246421075624390897672) (60846361032108546112270123960053261877422279562247322479086348094285920814848642661195506118138218577246898267578353329290769685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38061035257803609892237436598411755876415354322238884683378064822794198951108742278872456277378144120394714326930599608036893568069062961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9166157456656434557023888483399026320083877982988665070424423886313459914529159124032353993240213036698449594168136869097324681486531806122828682141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34050052563 : Int) * (2428921281331215029976251440217546644302186552698520848370223141512375849640559073480548752617255472155270872906976114537189681 : Int) * (9166157456656434557023888483399026320083877982988665070424423886313459914529159124032353993240213036698449594168136869097324681486531806122828682141 : Int) = (82704897300717182383346982181111915393393716575216404379357450852535384995272821108719264384701632647686356119985429309376817056351202403 : Int) * 240827854381 * 38061035257803609892237436598411755876415354322238884683378064822794198951108742278872456277378144120394714326930599608036893568069062961 := rfl
  have hBridge32 : ((-q11EdgeS000G007082F02LogY) * q11EdgeS000G007082F02LogP6) = N3.frac (82704897300717182383346982181111915393393716575216404379357450852535384995272821108719264384701632647686356119985429309376817056351202403) (9166157456656434557023888483399026320083877982988665070424423886313459914529159124032353993240213036698449594168136869097324681486531806122828682141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (240827854381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34050052563 : Int) * (-34050052563 : Int) * (57998055445756140893161 : Int) = (1159406079543062868969 : Int) * 240827854381 * 240827854381 := rfl
  have hBridge37 : (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) = N3.frac (1159406079543062868969) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G007082F02LogY ^ 2) = (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogY) := pow_two q11EdgeS000G007082F02LogY
  have hBridge39 : (q11EdgeS000G007082F02LogY ^ 2) = N3.frac (1159406079543062868969) (57998055445756140893161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57998055445756140893161 - (1159406079543062868969 : Int) * 1) * (57998055445756140893161 : Int) = (56838649366213078024192 : Int) * 1 * 57998055445756140893161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G007082F02LogY ^ 2)) = N3.frac (56838649366213078024192) (57998055445756140893161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9166157456656434557023888483399026320083877982988665070424423886313459914529159124032353993240213036698449594168136869097324681486531806122828682141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57998055445756140893161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8982922025750723487052880095896371385861243864236180335543592544201625318542634273020965771578043007138405650883016283701383945054367304091279818752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56838649366213078024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (82704897300717182383346982181111915393393716575216404379357450852535384995272821108719264384701632647686356119985429309376817056351202403 : Int) * 57998055445756140893161 * (8982922025750723487052880095896371385861243864236180335543592544201625318542634273020965771578043007138405650883016283701383945054367304091279818752 : Int) = (82704897300717182383346982181111915393393716575216404379357450852535384995272821108719264384701632647686356119985429309376817056351202403 : Int) * 9166157456656434557023888483399026320083877982988665070424423886313459914529159124032353993240213036698449594168136869097324681486531806122828682141 * (56838649366213078024192 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G007082F02LogY) * q11EdgeS000G007082F02LogP6) / ((1 : Rat) - (q11EdgeS000G007082F02LogY ^ 2))) = N3.frac (82704897300717182383346982181111915393393716575216404379357450852535384995272821108719264384701632647686356119985429309376817056351202403) (8982922025750723487052880095896371385861243864236180335543592544201625318542634273020965771578043007138405650883016283701383945054367304091279818752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8982922025750723487052880095896371385861243864236180335543592544201625318542634273020965771578043007138405650883016283701383945054367304091279818752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4491461012875361743526440047948185692930621932118090167771796272100812659271317136510482885789021503569202825441508141850691972527183652045639909376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (82704897300717182383346982181111915393393716575216404379357450852535384995272821108719264384701632647686356119985429309376817056351202403 : Int) * (4491461012875361743526440047948185692930621932118090167771796272100812659271317136510482885789021503569202825441508141850691972527183652045639909376 : Int) = (82704897300717182383346982181111915393393716575216404379357450852535384995272821108719264384701632647686356119985429309376817056351202403 : Int) * 1 * 8982922025750723487052880095896371385861243864236180335543592544201625318542634273020965771578043007138405650883016283701383945054367304091279818752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G007082F02LogY) * q11EdgeS000G007082F02LogP6) / ((1 : Rat) - (q11EdgeS000G007082F02LogY ^ 2)))) = N3.frac (82704897300717182383346982181111915393393716575216404379357450852535384995272821108719264384701632647686356119985429309376817056351202403) (4491461012875361743526440047948185692930621932118090167771796272100812659271317136510482885789021503569202825441508141850691972527183652045639909376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G007082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G007082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G007082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G007082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((827111207273 : Int) * 137438953472 - (103388900909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G007082F02LogUp - q11EdgeS000G007082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827111207272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (103388900909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (827111207272 : Int) = (1 : Int) * 1099511627776 * (103388900909 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G007082F02LogUp - q11EdgeS000G007082F02LogDown) / q11EdgeS000G007082F02LogDown) = N3.frac (1) (827111207272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (60846361032108546112270123960053261877422279562247322479086348094285920814848642661195506118138218577246898267578353329290769685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4491461012875361743526440047948185692930621932118090167771796272100812659271317136510482885789021503569202825441508141850691972527183652045639909376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (247030355708144895893954202637150213111184206266494959227448794965544696259922442508076558718396182696306155399282947801788058488995100862510195015680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17321877670734156338853627480710296080947509644862002005015460776353195176385969911106908298091002541892974246421075624390897672 : Int) * 4491461012875361743526440047948185692930621932118090167771796272100812659271317136510482885789021503569202825441508141850691972527183652045639909376 - (82704897300717182383346982181111915393393716575216404379357450852535384995272821108719264384701632647686356119985429309376817056351202403 : Int) * 60846361032108546112270123960053261877422279562247322479086348094285920814848642661195506118138218577246898267578353329290769685) * (247030355708144895893954202637150213111184206266494959227448794965544696259922442508076558718396182696306155399282947801788058488995100862510195015680 : Int) = (-70325152239641228166775385884515899088311240934986235245226388488564062772675337609208734953790882579294907601210935477119019542166175020343531309381 : Int) * 60846361032108546112270123960053261877422279562247322479086348094285920814848642661195506118138218577246898267578353329290769685 * 4491461012875361743526440047948185692930621932118090167771796272100812659271317136510482885789021503569202825441508141850691972527183652045639909376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082F02LogY) * q11EdgeS000G007082F02LogP6) / ((1 : Rat) - (q11EdgeS000G007082F02LogY ^ 2))))) = N3.frac (-70325152239641228166775385884515899088311240934986235245226388488564062772675337609208734953790882579294907601210935477119019542166175020343531309381) (247030355708144895893954202637150213111184206266494959227448794965544696259922442508076558718396182696306155399282947801788058488995100862510195015680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G007082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (247030355708144895893954202637150213111184206266494959227448794965544696259922442508076558718396182696306155399282947801788058488995100862510195015680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4711730112231157224539836933844570409988102078752421555088973902998823094557236528550654577606128362585185153947504955325852556018735902071193600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-70325152239641228166775385884515899088311240934986235245226388488564062772675337609208734953790882579294907601210935477119019542166175020343531309381 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 247030355708144895893954202637150213111184206266494959227448794965544696259922442508076558718396182696306155399282947801788058488995100862510195015680) * (4711730112231157224539836933844570409988102078752421555088973902998823094557236528550654577606128362585185153947504955325852556018735902071193600000000000000000000 : Int) = (14988266384496000380451357203349637265400000029259833624348821967290621337746852619414253390847194083780989265564668056820484464425359209925828778872284174515910031 : Int) * 247030355708144895893954202637150213111184206266494959227448794965544696259922442508076558718396182696306155399282947801788058488995100862510195015680 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082F02LogY) * q11EdgeS000G007082F02LogP6) / ((1 : Rat) - (q11EdgeS000G007082F02LogY ^ 2))))) + ((q11EdgeS000G007082F02LogK : Rat) * L2.lo)) = N3.frac (14988266384496000380451357203349637265400000029259833624348821967290621337746852619414253390847194083780989265564668056820484464425359209925828778872284174515910031) (4711730112231157224539836933844570409988102078752421555088973902998823094557236528550654577606128362585185153947504955325852556018735902071193600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (60846361032108546112270123960053261877422279562247322479086348094285920814848642661195506118138218577246898267578353329290769685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4491461012875361743526440047948185692930621932118090167771796272100812659271317136510482885789021503569202825441508141850691972527183652045639909376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (35290050815449270841993457519592887587312029466642137032492684995077813751417491786868079816913740385186593628468992543112579784142157266072885002240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17321877670734156338853627480710296080947509644862002005015460776353195176385969911106908298091002541892974246421075624390897672 : Int) * 4491461012875361743526440047948185692930621932118090167771796272100812659271317136510482885789021503569202825441508141850691972527183652045639909376 + (82704897300717182383346982181111915393393716575216404379357450852535384995272821108719264384701632647686356119985429309376817056351202403 : Int) * 60846361032108546112270123960053261877422279562247322479086348094285920814848642661195506118138218577246898267578353329290769685) * (35290050815449270841993457519592887587312029466642137032492684995077813751417491786868079816913740385186593628468992543112579784142157266072885002240 : Int) = (-10046450318649098494813785117478247292626990034530418060278940572404963311270920751389817804547394785282532572852205186274374616876389306306414149293 : Int) * 60846361032108546112270123960053261877422279562247322479086348094285920814848642661195506118138218577246898267578353329290769685 * 4491461012875361743526440047948185692930621932118090167771796272100812659271317136510482885789021503569202825441508141850691972527183652045639909376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082F02LogY) * q11EdgeS000G007082F02LogP6) / ((1 : Rat) - (q11EdgeS000G007082F02LogY ^ 2))))) = N3.frac (-10046450318649098494813785117478247292626990034530418060278940572404963311270920751389817804547394785282532572852205186274374616876389306306414149293) (35290050815449270841993457519592887587312029466642137032492684995077813751417491786868079816913740385186593628468992543112579784142157266072885002240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (35290050815449270841993457519592887587312029466642137032492684995077813751417491786868079816913740385186593628468992543112579784142157266072885002240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827111207272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (247030355708144895893954202637150213111184206266494959227448794965544696259922442508076558718396182696306155399282947801788058488995100862510195015680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10046450318649098494813785117478247292626990034530418060278940572404963311270920751389817804547394785282532572852205186274374616876389306306414149293 : Int) * 827111207272 + (1 : Int) * 35290050815449270841993457519592887587312029466642137032492684995077813751417491786868079816913740385186593628468992543112579784142157266072885002240) * (247030355708144895893954202637150213111184206266494959227448794965544696259922442508076558718396182696306155399282947801788058488995100862510195015680 : Int) = (-70325152230245023028595335809234236046416021932933895277379302353907610025724982454730986813066249088932503368597464786461550221372626201662906791611 : Int) * 35290050815449270841993457519592887587312029466642137032492684995077813751417491786868079816913740385186593628468992543112579784142157266072885002240 * 827111207272 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082F02LogY) * q11EdgeS000G007082F02LogP6) / ((1 : Rat) - (q11EdgeS000G007082F02LogY ^ 2))))) + ((q11EdgeS000G007082F02LogUp - q11EdgeS000G007082F02LogDown) / q11EdgeS000G007082F02LogDown)) = N3.frac (-70325152230245023028595335809234236046416021932933895277379302353907610025724982454730986813066249088932503368597464786461550221372626201662906791611) (247030355708144895893954202637150213111184206266494959227448794965544696259922442508076558718396182696306155399282947801788058488995100862510195015680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G007082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (247030355708144895893954202637150213111184206266494959227448794965544696259922442508076558718396182696306155399282947801788058488995100862510195015680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4711730112231157224539836933844570409988102078752421555088973902998823094557236528550654577606128362585185153947504955325852556018735902071193600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-70325152230245023028595335809234236046416021932933895277379302353907610025724982454730986813066249088932503368597464786461550221372626201662906791611 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 247030355708144895893954202637150213111184206266494959227448794965544696259922442508076558718396182696306155399282947801788058488995100862510195015680) * (4711730112231157224539836933844570409988102078752421555088973902998823094557236528550654577606128362585185153947504955325852556018735902071193600000000000000000000 : Int) = (14988266384675218770714250915466305728560800772653504489091158377164372549735065188256291957856628701832571354534956364089371032452664117871262677992900620139547249 : Int) * 247030355708144895893954202637150213111184206266494959227448794965544696259922442508076558718396182696306155399282947801788058488995100862510195015680 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082F02LogY) * q11EdgeS000G007082F02LogP6) / ((1 : Rat) - (q11EdgeS000G007082F02LogY ^ 2))))) + ((q11EdgeS000G007082F02LogUp - q11EdgeS000G007082F02LogDown) / q11EdgeS000G007082F02LogDown)) + ((q11EdgeS000G007082F02LogK : Rat) * L2.hi)) = N3.frac (14988266384675218770714250915466305728560800772653504489091158377164372549735065188256291957856628701832571354534956364089371032452664117871262677992900620139547249) (4711730112231157224539836933844570409988102078752421555088973902998823094557236528550654577606128362585185153947504955325852556018735902071193600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4711730112231157224539836933844570409988102078752421555088973902998823094557236528550654577606128362585185153947504955325852556018735902071193600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497605503162 : Int) * 4711730112231157224539836933844570409988102078752421555088973902998823094557236528550654577606128362585185153947504955325852556018735902071193600000000000000000000 ≤ (14988266384496000380451357203349637265400000029259833624348821967290621337746852619414253390847194083780989265564668056820484464425359209925828778872284174515910031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3696272881399275330512713410930954333645754349805879607252065191791423743276782913584737665716732605095419140834871640711693096150247609817367133232694994776621056 rfl
  have hInt115 : (14988266384496000380451357203349637265400000029259833624348821967290621337746852619414253390847194083780989265564668056820484464425359209925828778872284174515910031 : Int) * 1099511627776 < ((3497605503162 : Int)+1) * 4711730112231157224539836933844570409988102078752421555088973902998823094557236528550654577606128362585185153947504955325852556018735902071193600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1015457230831881894027123522913616076342347728946541947836908711207399351280453614965916911889395757489766013112633314614159459868488292253826466767305005223378943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082F02LogY) * q11EdgeS000G007082F02LogP6) / ((1 : Rat) - (q11EdgeS000G007082F02LogY ^ 2))))) + ((q11EdgeS000G007082F02LogK : Rat) * L2.lo))) = N3.frac (3497605503162) 1099511627776 := root129_rdn_cert (3497605503162 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4711730112231157224539836933844570409988102078752421555088973902998823094557236528550654577606128362585185153947504955325852556018735902071193600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497605503205 : Int)-1) * 4711730112231157224539836933844570409988102078752421555088973902998823094557236528550654577606128362585185153947504955325852556018735902071193600000000000000000000 < (14988266384675218770714250915466305728560800772653504489091158377164372549735065188256291957856628701832571354534956364089371032452664117871262677992900620139547249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2856312173039365881312838541515312518511397911036007135195275014253300664085132945171154649599197552325795100272786847830062292721201931546799021433444019652788223 rfl
  have hInt119 : (14988266384675218770714250915466305728560800772653504489091158377164372549735065188256291957856628701832571354534956364089371032452664117871262677992900620139547249 : Int) * 1099511627776 ≤ (3497605503205 : Int) * 4711730112231157224539836933844570409988102078752421555088973902998823094557236528550654577606128362585185153947504955325852556018735902071193600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1855417939191791343226998392329257891476704167716414419893698888745522430472103583379499928006930810259390053674718107495790263297533970524394578566555980347211776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082F02LogY) * q11EdgeS000G007082F02LogP6) / ((1 : Rat) - (q11EdgeS000G007082F02LogY ^ 2))))) + ((q11EdgeS000G007082F02LogUp - q11EdgeS000G007082F02LogDown) / q11EdgeS000G007082F02LogDown)) + ((q11EdgeS000G007082F02LogK : Rat) * L2.hi))) = N3.frac (3497605503205) 1099511627776 := root129_rup_cert (3497605503205 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G007082F02LogPositive.lo = N3.frac (1748802751581) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G007082F02LogPositive.hi = N3.frac (3497605503205) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497605503162 : Int) * 549755813888 = (1748802751581 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082F02LogY) * q11EdgeS000G007082F02LogP6) / ((1 : Rat) - (q11EdgeS000G007082F02LogY ^ 2))))) + ((q11EdgeS000G007082F02LogK : Rat) * L2.lo))) = q11EdgeS000G007082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497605503205 : Int) * 1099511627776 = (3497605503205 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G007082F02LogY * q11EdgeS000G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082F02LogY) * q11EdgeS000G007082F02LogP6) / ((1 : Rat) - (q11EdgeS000G007082F02LogY ^ 2))))) + ((q11EdgeS000G007082F02LogUp - q11EdgeS000G007082F02LogDown) / q11EdgeS000G007082F02LogDown)) + ((q11EdgeS000G007082F02LogK : Rat) * L2.hi))) = q11EdgeS000G007082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G007082F02LogValue : QI := ⟨((1748802751581 : Rat) / 549755813888), ((3497605503205 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082F02LogValue_exact : logI q11EdgeS000G007082F02LogArgument = q11EdgeS000G007082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082F02LogArgument q11EdgeS000G007082F02LogK q11EdgeS000G007082F02LogPositive q11EdgeS000G007082F02LogValue q11EdgeS000G007082F02LogK_exact q11EdgeS000G007082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F02LogArgument = N3.frac (601842437976136058666937954504080234627095561) (25001654585010863733774739594080414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001654585010863733774739594080414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001654585010863733774739594080414024999999 rfl
  have hInt7 : (0 : Int) * 25001654585010863733774739594080414025000000 < (601842437976136058666937954504080234627095561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 601842437976136058666937954504080234627095560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082F02LogPositive.lo = N3.frac (1748802751581) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G007082F02LogPositive.hi = N3.frac (3497605503205) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G007082F02LogValue.lo = N3.frac (1748802751581) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G007082F02LogValue.hi = N3.frac (3497605503205) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1748802751581 : Int) * 549755813888 = (1748802751581 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G007082F02LogPositive.lo = q11EdgeS000G007082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497605503205 : Int) * 1099511627776 = (3497605503205 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G007082F02LogPositive.hi = q11EdgeS000G007082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082F02AtanMagnitude : Rat := ((24532388787953131996669 : Rat) / 65866021950000000000)
def q11EdgeS000G007082F02AtanReduced : Rat := ((65866021950000000000 : Rat) / 24532388787953131996669)
def q11EdgeS000G007082F02AtanRatio : Rat := ((65866021950000000000 : Rat) / 24532388787953131996669)
def q11EdgeS000G007082F02AtanDown : Rat := ((369004307 : Rat) / 137438953472)
def q11EdgeS000G007082F02AtanUp : Rat := ((2952034457 : Rat) / 1099511627776)
def q11EdgeS000G007082F02AtanIndex : Nat := 0
theorem q11EdgeS000G007082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082F02AtanArgument = q11EdgeS000G007082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082F02AtanArgument = N3.frac (24532388787953131996669) (65866021950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (0 : Int) * 65866021950000000000 ≤ (24532388787953131996669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24532388787953131996669 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082F02AtanMagnitude = N3.frac (24532388787953131996669) (65866021950000000000) := rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24532388787953131996669 : Int) * 65866021950000000000 = (24532388787953131996669 : Int) * 65866021950000000000 := rfl
  have hBridge11 : q11EdgeS000G007082F02AtanArgument = q11EdgeS000G007082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082F02AtanMagnitude = q11EdgeS000G007082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G007082F02AtanMagnitude = N3.frac (24532388787953131996669) (65866021950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (1 : Int) * 65866021950000000000 < (24532388787953131996669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24466522766003131996668 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24532388787953131996669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24532388787953131996669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65866021950000000000 * (24532388787953131996669 : Int) = (65866021950000000000 : Int) * 1 * (24532388787953131996669 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082F02AtanMagnitude) = N3.frac (65866021950000000000) (24532388787953131996669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082F02AtanReduced = N3.frac (65866021950000000000) (24532388787953131996669) := rfl
  have hInt14 : (24532388787953131996669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24532388787953131996669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65866021950000000000 : Int) * 24532388787953131996669 = (65866021950000000000 : Int) * 24532388787953131996669 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082F02AtanMagnitude) = q11EdgeS000G007082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082F02AtanIndex_exact : atIdx q11EdgeS000G007082F02AtanReduced = q11EdgeS000G007082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G007082F02AtanReduced = N3.frac (65866021950000000000) (24532388787953131996669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24532388787953131996669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24532388787953131996668 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (65866021950000000000 : Int) * 8 < (1 : Int) * 24532388787953131996669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24005460612353131996668 rfl
  have hBridge13 : q11EdgeS000G007082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082F02AtanIndex]
theorem q11EdgeS000G007082F02AtanRatio_exact : (q11EdgeS000G007082F02AtanReduced - (q11EdgeS000G007082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082F02AtanReduced * ((q11EdgeS000G007082F02AtanIndex : Rat) / 4)) = q11EdgeS000G007082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G007082F02AtanReduced = N3.frac (65866021950000000000) (24532388787953131996669) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24532388787953131996669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24532388787953131996669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65866021950000000000 : Int) * 1 - (0 : Int) * 24532388787953131996669) * (24532388787953131996669 : Int) = (65866021950000000000 : Int) * 24532388787953131996669 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082F02AtanReduced - ((q11EdgeS000G007082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (65866021950000000000) (24532388787953131996669) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24532388787953131996669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65866021950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24532388787953131996669 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082F02AtanReduced * ((q11EdgeS000G007082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082F02AtanReduced * ((q11EdgeS000G007082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24532388787953131996669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24532388787953131996669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65866021950000000000 : Int) * 1 * (24532388787953131996669 : Int) = (65866021950000000000 : Int) * 24532388787953131996669 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082F02AtanReduced - ((q11EdgeS000G007082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082F02AtanReduced * ((q11EdgeS000G007082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65866021950000000000) (24532388787953131996669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082F02AtanRatio = N3.frac (65866021950000000000) (24532388787953131996669) := rfl
  have hInt35 : (24532388787953131996669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24532388787953131996669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65866021950000000000 : Int) * 24532388787953131996669 = (65866021950000000000 : Int) * 24532388787953131996669 := rfl
  have hBridge38 : ((q11EdgeS000G007082F02AtanReduced - ((q11EdgeS000G007082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082F02AtanReduced * ((q11EdgeS000G007082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082F02AtanDown_exact : rdn q11EdgeS000G007082F02AtanRatio = q11EdgeS000G007082F02AtanDown := by
  have hBridge1 : q11EdgeS000G007082F02AtanRatio = N3.frac (65866021950000000000) (24532388787953131996669) := rfl
  have hInt2 : 0 < (24532388787953131996669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2952034456 : Int) * 24532388787953131996669 ≤ (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19348522315917034772936 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 < ((2952034456 : Int)+1) * 24532388787953131996669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5183866472036097223732 rfl
  have hBridge5 : (rdn q11EdgeS000G007082F02AtanRatio) = N3.frac (2952034456) 1099511627776 := root129_rdn_cert (2952034456 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082F02AtanDown = N3.frac (369004307) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2952034456 : Int) * 137438953472 = (369004307 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082F02AtanRatio) = q11EdgeS000G007082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082F02AtanUp_exact : rup q11EdgeS000G007082F02AtanRatio = q11EdgeS000G007082F02AtanUp := by
  have hBridge1 : q11EdgeS000G007082F02AtanRatio = N3.frac (65866021950000000000) (24532388787953131996669) := rfl
  have hInt2 : 0 < (24532388787953131996669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2952034457 : Int)-1) * 24532388787953131996669 < (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19348522315917034772935 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 ≤ (2952034457 : Int) * 24532388787953131996669 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5183866472036097223733 rfl
  have hBridge5 : (rup q11EdgeS000G007082F02AtanRatio) = N3.frac (2952034457) 1099511627776 := root129_rup_cert (2952034457 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082F02AtanUp = N3.frac (2952034457) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2952034457 : Int) * 1099511627776 = (2952034457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082F02AtanRatio) = q11EdgeS000G007082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082F02AtanH0 : Rat := ((1190426403976926537007386339710912778297364080184794529239984084585808733896542847924515385183104590170959104557291 : Rat) / (495 * 2 ^ 370))
def q11EdgeS000G007082F02AtanH1 : Rat := ((21006842649687130869374157603961656643123686153757482739595986958719181000452618231738387661 : Rat) / (495 * 2 ^ 296))
def q11EdgeS000G007082F02AtanH2 : Rat := ((667255244377497361612507419743013950824346778783472877948840993894971 : Rat) / (495 * 2 ^ 222))
def q11EdgeS000G007082F02AtanH3 : Rat := ((35324182346357410650255578762202324332905411375 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G007082F02AtanH4 : Rat := ((207782899768657128450383 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G007082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082F02AtanP1 : Rat := ((136164178584550249 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G007082F02AtanP2 : Rat := ((18540683529605292651259637605962001 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G007082F02AtanP3 : Rat := ((2524576943204804512169181910205395091615029569088249 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G007082F02AtanP4 : Rat := ((343756945744976972820234987320406249551854535667538981297220655924001 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G007082F02AtanP5 : Rat := ((46807382150098595363701418776658133672946457181434833907532717033009104064496109626249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G007082F02AtanP6 : Rat := ((6373488742161314747531304019559330266139662606518407128661290760828176238750584751624195249877149886001 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G007082F02AtanH6_exact : hsum (-q11EdgeS000G007082F02AtanDown ^ 2) 6 0 = q11EdgeS000G007082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G007082F02AtanDown = N3.frac (369004307) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (369004307 : Int) * (369004307 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (136164178584550249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F02AtanDown ^ 2) = (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) := pow_two q11EdgeS000G007082F02AtanDown
  have hBridge8 : (q11EdgeS000G007082F02AtanDown ^ 2) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F02AtanDown ^ 2)) = N3.frac (-136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082F02AtanH5_exact : hsum (-q11EdgeS000G007082F02AtanDown ^ 2) 5 1 = q11EdgeS000G007082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G007082F02AtanDown = N3.frac (369004307) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (369004307 : Int) * (369004307 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (136164178584550249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F02AtanDown ^ 2) = (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) := pow_two q11EdgeS000G007082F02AtanDown
  have hBridge8 : (q11EdgeS000G007082F02AtanDown ^ 2) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F02AtanDown ^ 2)) = N3.frac (-136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-136164178584550249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH6)) = q11EdgeS000G007082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F02AtanDown ^ 2) 5 0 q11EdgeS000G007082F02AtanH6 q11EdgeS000G007082F02AtanH5 q11EdgeS000G007082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b0de92c50d2c30d4 : q11EdgeS000G007082F02AtanH4 = N3.frac (207782899768657128450383) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F02AtanH4_exact : hsum (-q11EdgeS000G007082F02AtanDown ^ 2) 4 2 = q11EdgeS000G007082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G007082F02AtanDown = N3.frac (369004307) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (369004307 : Int) * (369004307 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (136164178584550249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F02AtanDown ^ 2) = (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) := pow_two q11EdgeS000G007082F02AtanDown
  have hBridge8 : (q11EdgeS000G007082F02AtanDown ^ 2) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F02AtanDown ^ 2)) = N3.frac (-136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F02AtanH4 = N3.frac (207782899768657128450383) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b0de92c50d2c30d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-136164178584550249 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-136164178584550249 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH5) = N3.frac (-136164178584550249) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-136164178584550249 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207782899768657128450383 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH5)) = N3.frac (207782899768657128450383) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207782899768657128450383 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207782899768657128450383 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH5)) = q11EdgeS000G007082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F02AtanDown ^ 2) 4 1 q11EdgeS000G007082F02AtanH5 q11EdgeS000G007082F02AtanH4 q11EdgeS000G007082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_937c2c539ed8c564 : q11EdgeS000G007082F02AtanH3 = N3.frac (35324182346357410650255578762202324332905411375) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F02AtanH3_exact : hsum (-q11EdgeS000G007082F02AtanDown ^ 2) 3 3 = q11EdgeS000G007082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G007082F02AtanDown = N3.frac (369004307) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (369004307 : Int) * (369004307 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (136164178584550249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F02AtanDown ^ 2) = (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) := pow_two q11EdgeS000G007082F02AtanDown
  have hBridge8 : (q11EdgeS000G007082F02AtanDown ^ 2) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F02AtanDown ^ 2)) = N3.frac (-136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F02AtanH3 = N3.frac (35324182346357410650255578762202324332905411375) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_937c2c539ed8c564
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F02AtanH4 = N3.frac (207782899768657128450383) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b0de92c50d2c30d4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-136164178584550249 : Int) * (207782899768657128450383 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-28292587870915133856997381811470366795367 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH4) = N3.frac (-28292587870915133856997381811470366795367) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-28292587870915133856997381811470366795367 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35324182346357410650255578762202324332905411375 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH4)) = N3.frac (35324182346357410650255578762202324332905411375) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35324182346357410650255578762202324332905411375 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35324182346357410650255578762202324332905411375 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH4)) = q11EdgeS000G007082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F02AtanDown ^ 2) 3 2 q11EdgeS000G007082F02AtanH4 q11EdgeS000G007082F02AtanH3 q11EdgeS000G007082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_db16e69b970f5ff0 : q11EdgeS000G007082F02AtanH2 = N3.frac (667255244377497361612507419743013950824346778783472877948840993894971) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F02AtanH2_exact : hsum (-q11EdgeS000G007082F02AtanDown ^ 2) 2 4 = q11EdgeS000G007082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G007082F02AtanDown = N3.frac (369004307) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (369004307 : Int) * (369004307 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (136164178584550249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F02AtanDown ^ 2) = (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) := pow_two q11EdgeS000G007082F02AtanDown
  have hBridge8 : (q11EdgeS000G007082F02AtanDown ^ 2) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F02AtanDown ^ 2)) = N3.frac (-136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F02AtanH2 = N3.frac (667255244377497361612507419743013950824346778783472877948840993894971) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_db16e69b970f5ff0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F02AtanH3 = N3.frac (35324182346357410650255578762202324332905411375) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_937c2c539ed8c564
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-136164178584550249 : Int) * (35324182346357410650255578762202324332905411375 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-687126896194661100240732144381669634509134881258191694671954625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH3) = N3.frac (-687126896194661100240732144381669634509134881258191694671954625) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-687126896194661100240732144381669634509134881258191694671954625 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (667255244377497361612507419743013950824346778783472877948840993894971 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH3)) = N3.frac (667255244377497361612507419743013950824346778783472877948840993894971) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (667255244377497361612507419743013950824346778783472877948840993894971 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (667255244377497361612507419743013950824346778783472877948840993894971 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH3)) = q11EdgeS000G007082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F02AtanDown ^ 2) 2 3 q11EdgeS000G007082F02AtanH3 q11EdgeS000G007082F02AtanH2 q11EdgeS000G007082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_374f8310209d527c : q11EdgeS000G007082F02AtanH1 = N3.frac (21006842649687130869374157603961656643123686153757482739595986958719181000452618231738387661) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F02AtanH1_exact : hsum (-q11EdgeS000G007082F02AtanDown ^ 2) 1 5 = q11EdgeS000G007082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G007082F02AtanDown = N3.frac (369004307) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (369004307 : Int) * (369004307 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (136164178584550249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F02AtanDown ^ 2) = (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) := pow_two q11EdgeS000G007082F02AtanDown
  have hBridge8 : (q11EdgeS000G007082F02AtanDown ^ 2) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F02AtanDown ^ 2)) = N3.frac (-136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F02AtanH1 = N3.frac (21006842649687130869374157603961656643123686153757482739595986958719181000452618231738387661) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_374f8310209d527c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F02AtanH2 = N3.frac (667255244377497361612507419743013950824346778783472877948840993894971) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_db16e69b970f5ff0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-136164178584550249 : Int) * (667255244377497361612507419743013950824346778783472877948840993894971 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-90856262256895269188557760055642719581655922484845089211425247876153356791550777897779 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH2) = N3.frac (-90856262256895269188557760055642719581655922484845089211425247876153356791550777897779) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-90856262256895269188557760055642719581655922484845089211425247876153356791550777897779 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (21006842649687130869374157603961656643123686153757482739595986958719181000452618231738387661 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH2)) = N3.frac (21006842649687130869374157603961656643123686153757482739595986958719181000452618231738387661) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (21006842649687130869374157603961656643123686153757482739595986958719181000452618231738387661 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (21006842649687130869374157603961656643123686153757482739595986958719181000452618231738387661 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH2)) = q11EdgeS000G007082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F02AtanDown ^ 2) 1 4 q11EdgeS000G007082F02AtanH2 q11EdgeS000G007082F02AtanH1 q11EdgeS000G007082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_df9cf3b1d1e55b3e : q11EdgeS000G007082F02AtanH0 = N3.frac (1190426403976926537007386339710912778297364080184794529239984084585808733896542847924515385183104590170959104557291) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F02AtanH0_exact : hsum (-q11EdgeS000G007082F02AtanDown ^ 2) 0 6 = q11EdgeS000G007082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G007082F02AtanDown = N3.frac (369004307) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (369004307 : Int) * (369004307 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (136164178584550249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F02AtanDown ^ 2) = (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) := pow_two q11EdgeS000G007082F02AtanDown
  have hBridge8 : (q11EdgeS000G007082F02AtanDown ^ 2) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F02AtanDown ^ 2)) = N3.frac (-136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F02AtanH0 = N3.frac (1190426403976926537007386339710912778297364080184794529239984084585808733896542847924515385183104590170959104557291) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_df9cf3b1d1e55b3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F02AtanH1 = N3.frac (21006842649687130869374157603961656643123686153757482739595986958719181000452618231738387661) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_374f8310209d527c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-136164178584550249 : Int) * (21006842649687130869374157603961656643123686153757482739595986958719181000452618231738387661 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-2860379474049545233585189666374138821890205854646824127563064437376753549879898364363118166970021868096077589 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH1) = N3.frac (-2860379474049545233585189666374138821890205854646824127563064437376753549879898364363118166970021868096077589) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-2860379474049545233585189666374138821890205854646824127563064437376753549879898364363118166970021868096077589 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1190426403976926537007386339710912778297364080184794529239984084585808733896542847924515385183104590170959104557291 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH1)) = N3.frac (1190426403976926537007386339710912778297364080184794529239984084585808733896542847924515385183104590170959104557291) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1190426403976926537007386339710912778297364080184794529239984084585808733896542847924515385183104590170959104557291 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1190426403976926537007386339710912778297364080184794529239984084585808733896542847924515385183104590170959104557291 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082F02AtanDown ^ 2)) * q11EdgeS000G007082F02AtanH1)) = q11EdgeS000G007082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F02AtanDown ^ 2) 0 5 q11EdgeS000G007082F02AtanH1 q11EdgeS000G007082F02AtanH0 q11EdgeS000G007082F02AtanH1_exact hBridge33
theorem q11EdgeS000G007082F02AtanP0_exact : (q11EdgeS000G007082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G007082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_69d6afe66c5f0c95 : q11EdgeS000G007082F02AtanP1 = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F02AtanP1_exact : (q11EdgeS000G007082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G007082F02AtanP1 = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_69d6afe66c5f0c95
  have hBridge2 : q11EdgeS000G007082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082F02AtanDown = N3.frac (369004307) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (369004307 : Int) * (369004307 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (136164178584550249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F02AtanDown ^ 2) = (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) := pow_two q11EdgeS000G007082F02AtanDown
  have hBridge10 : (q11EdgeS000G007082F02AtanDown ^ 2) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (136164178584550249 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (136164178584550249 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F02AtanP0 * (q11EdgeS000G007082F02AtanDown ^ 2)) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136164178584550249 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (136164178584550249 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F02AtanP0 * (q11EdgeS000G007082F02AtanDown ^ 2)) = q11EdgeS000G007082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F02AtanDown ^ 2) 0 q11EdgeS000G007082F02AtanP0 q11EdgeS000G007082F02AtanP1 q11EdgeS000G007082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_213b0f0cff90a111 : q11EdgeS000G007082F02AtanP2 = N3.frac (18540683529605292651259637605962001) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F02AtanP2_exact : (q11EdgeS000G007082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G007082F02AtanP2 = N3.frac (18540683529605292651259637605962001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_213b0f0cff90a111
  have hBridge2 : q11EdgeS000G007082F02AtanP1 = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_69d6afe66c5f0c95
  have hBridge3 : q11EdgeS000G007082F02AtanDown = N3.frac (369004307) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (369004307 : Int) * (369004307 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (136164178584550249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F02AtanDown ^ 2) = (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) := pow_two q11EdgeS000G007082F02AtanDown
  have hBridge10 : (q11EdgeS000G007082F02AtanDown ^ 2) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136164178584550249 : Int) * (136164178584550249 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (18540683529605292651259637605962001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F02AtanP1 * (q11EdgeS000G007082F02AtanDown ^ 2)) = N3.frac (18540683529605292651259637605962001) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18540683529605292651259637605962001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (18540683529605292651259637605962001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F02AtanP1 * (q11EdgeS000G007082F02AtanDown ^ 2)) = q11EdgeS000G007082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F02AtanDown ^ 2) 1 q11EdgeS000G007082F02AtanP1 q11EdgeS000G007082F02AtanP2 q11EdgeS000G007082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_05fe03a276e81eca : q11EdgeS000G007082F02AtanP3 = N3.frac (2524576943204804512169181910205395091615029569088249) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F02AtanP3_exact : (q11EdgeS000G007082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G007082F02AtanP3 = N3.frac (2524576943204804512169181910205395091615029569088249) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_05fe03a276e81eca
  have hBridge2 : q11EdgeS000G007082F02AtanP2 = N3.frac (18540683529605292651259637605962001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_213b0f0cff90a111
  have hBridge3 : q11EdgeS000G007082F02AtanDown = N3.frac (369004307) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (369004307 : Int) * (369004307 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (136164178584550249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F02AtanDown ^ 2) = (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) := pow_two q11EdgeS000G007082F02AtanDown
  have hBridge10 : (q11EdgeS000G007082F02AtanDown ^ 2) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18540683529605292651259637605962001 : Int) * (136164178584550249 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2524576943204804512169181910205395091615029569088249 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F02AtanP2 * (q11EdgeS000G007082F02AtanDown ^ 2)) = N3.frac (2524576943204804512169181910205395091615029569088249) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2524576943204804512169181910205395091615029569088249 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2524576943204804512169181910205395091615029569088249 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F02AtanP2 * (q11EdgeS000G007082F02AtanDown ^ 2)) = q11EdgeS000G007082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F02AtanDown ^ 2) 2 q11EdgeS000G007082F02AtanP2 q11EdgeS000G007082F02AtanP3 q11EdgeS000G007082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b0cf1b99efc43a74 : q11EdgeS000G007082F02AtanP4 = N3.frac (343756945744976972820234987320406249551854535667538981297220655924001) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F02AtanP4_exact : (q11EdgeS000G007082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G007082F02AtanP4 = N3.frac (343756945744976972820234987320406249551854535667538981297220655924001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b0cf1b99efc43a74
  have hBridge2 : q11EdgeS000G007082F02AtanP3 = N3.frac (2524576943204804512169181910205395091615029569088249) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_05fe03a276e81eca
  have hBridge3 : q11EdgeS000G007082F02AtanDown = N3.frac (369004307) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (369004307 : Int) * (369004307 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (136164178584550249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F02AtanDown ^ 2) = (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) := pow_two q11EdgeS000G007082F02AtanDown
  have hBridge10 : (q11EdgeS000G007082F02AtanDown ^ 2) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2524576943204804512169181910205395091615029569088249 : Int) * (136164178584550249 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (343756945744976972820234987320406249551854535667538981297220655924001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F02AtanP3 * (q11EdgeS000G007082F02AtanDown ^ 2)) = N3.frac (343756945744976972820234987320406249551854535667538981297220655924001) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (343756945744976972820234987320406249551854535667538981297220655924001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (343756945744976972820234987320406249551854535667538981297220655924001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F02AtanP3 * (q11EdgeS000G007082F02AtanDown ^ 2)) = q11EdgeS000G007082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F02AtanDown ^ 2) 3 q11EdgeS000G007082F02AtanP3 q11EdgeS000G007082F02AtanP4 q11EdgeS000G007082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ec364d2612c2d07f : q11EdgeS000G007082F02AtanP5 = N3.frac (46807382150098595363701418776658133672946457181434833907532717033009104064496109626249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F02AtanP5_exact : (q11EdgeS000G007082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G007082F02AtanP5 = N3.frac (46807382150098595363701418776658133672946457181434833907532717033009104064496109626249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ec364d2612c2d07f
  have hBridge2 : q11EdgeS000G007082F02AtanP4 = N3.frac (343756945744976972820234987320406249551854535667538981297220655924001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b0cf1b99efc43a74
  have hBridge3 : q11EdgeS000G007082F02AtanDown = N3.frac (369004307) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (369004307 : Int) * (369004307 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (136164178584550249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F02AtanDown ^ 2) = (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) := pow_two q11EdgeS000G007082F02AtanDown
  have hBridge10 : (q11EdgeS000G007082F02AtanDown ^ 2) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (343756945744976972820234987320406249551854535667538981297220655924001 : Int) * (136164178584550249 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (46807382150098595363701418776658133672946457181434833907532717033009104064496109626249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F02AtanP4 * (q11EdgeS000G007082F02AtanDown ^ 2)) = N3.frac (46807382150098595363701418776658133672946457181434833907532717033009104064496109626249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46807382150098595363701418776658133672946457181434833907532717033009104064496109626249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (46807382150098595363701418776658133672946457181434833907532717033009104064496109626249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F02AtanP4 * (q11EdgeS000G007082F02AtanDown ^ 2)) = q11EdgeS000G007082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F02AtanDown ^ 2) 4 q11EdgeS000G007082F02AtanP4 q11EdgeS000G007082F02AtanP5 q11EdgeS000G007082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_83d1075dcba636d0 : q11EdgeS000G007082F02AtanP6 = N3.frac (6373488742161314747531304019559330266139662606518407128661290760828176238750584751624195249877149886001) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F02AtanP6_exact : (q11EdgeS000G007082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G007082F02AtanP6 = N3.frac (6373488742161314747531304019559330266139662606518407128661290760828176238750584751624195249877149886001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_83d1075dcba636d0
  have hBridge2 : q11EdgeS000G007082F02AtanP5 = N3.frac (46807382150098595363701418776658133672946457181434833907532717033009104064496109626249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ec364d2612c2d07f
  have hBridge3 : q11EdgeS000G007082F02AtanDown = N3.frac (369004307) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (369004307 : Int) * (369004307 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (136164178584550249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F02AtanDown ^ 2) = (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanDown) := pow_two q11EdgeS000G007082F02AtanDown
  have hBridge10 : (q11EdgeS000G007082F02AtanDown ^ 2) = N3.frac (136164178584550249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46807382150098595363701418776658133672946457181434833907532717033009104064496109626249 : Int) * (136164178584550249 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (6373488742161314747531304019559330266139662606518407128661290760828176238750584751624195249877149886001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F02AtanP5 * (q11EdgeS000G007082F02AtanDown ^ 2)) = N3.frac (6373488742161314747531304019559330266139662606518407128661290760828176238750584751624195249877149886001) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6373488742161314747531304019559330266139662606518407128661290760828176238750584751624195249877149886001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (6373488742161314747531304019559330266139662606518407128661290760828176238750584751624195249877149886001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F02AtanP5 * (q11EdgeS000G007082F02AtanDown ^ 2)) = q11EdgeS000G007082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F02AtanDown ^ 2) 5 q11EdgeS000G007082F02AtanP5 q11EdgeS000G007082F02AtanP6 q11EdgeS000G007082F02AtanP5_exact hBridge19
def q11EdgeS000G007082F02AtanSeries : QI := ⟨((107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739 : Rat) / (6435 * 2 ^ 481)), ((107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS000G007082F02AtanShifted : QI := ⟨((107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739 : Rat) / (6435 * 2 ^ 481)), ((107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS000G007082F02AtanPositive : QI := ⟨((1201665189498226264221298335171810218842269213919033567496672912191499583818326452165691952583962340768066020999588798228794648556631359083781860346969140235341127 : Rat) / (122737884521484375 * 2 ^ 481)), ((1201665189498923222408007537819008651755837212681106873753367012960423014491448950670903330257459761102133161277850807889538544522127450504358182488329655851938489 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS000G007082F02AtanValue : QI := ⟨((1724156798815 : Rat) / 1099511627776), ((1724156798817 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4a4e52ff660aa3e6 : q11EdgeS000G007082F02AtanSeries.lo = N3.frac (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47c7054a85b4647a : q11EdgeS000G007082F02AtanSeries.hi = N3.frac (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F02AtanSeries_exact : atser q11EdgeS000G007082F02AtanRatio = q11EdgeS000G007082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082F02AtanRatio q11EdgeS000G007082F02AtanDown q11EdgeS000G007082F02AtanUp q11EdgeS000G007082F02AtanH0 q11EdgeS000G007082F02AtanP6 q11EdgeS000G007082F02AtanSeries
    q11EdgeS000G007082F02AtanDown_exact q11EdgeS000G007082F02AtanUp_exact q11EdgeS000G007082F02AtanH0_exact q11EdgeS000G007082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F02AtanDown = N3.frac (369004307) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G007082F02AtanUp = N3.frac (2952034457) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082F02AtanH0 = N3.frac (1190426403976926537007386339710912778297364080184794529239984084585808733896542847924515385183104590170959104557291) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_df9cf3b1d1e55b3e
  have hBridge7 : q11EdgeS000G007082F02AtanP6 = N3.frac (6373488742161314747531304019559330266139662606518407128661290760828176238750584751624195249877149886001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_83d1075dcba636d0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (369004307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369004307 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (369004307 : Int) * (1190426403976926537007386339710912778297364080184794529239984084585808733896542847924515385183104590170959104557291 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (439272470234007820778320450166291950093063472335282537199591563823615733886041203294192188020329577404553775902503707252337 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanH0) = N3.frac (439272470234007820778320450166291950093063472335282537199591563823615733886041203294192188020329577404553775902503707252337) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (369004307 : Int) * (6373488742161314747531304019559330266139662606518407128661290760828176238750584751624195249877149886001 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2351844796473537630621668800543805110240991765332138505255519434924903919054026072117853292613609528818928006307 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanP6) = N3.frac (2351844796473537630621668800543805110240991765332138505255519434924903919054026072117853292613609528818928006307) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2351844796473537630621668800543805110240991765332138505255519434924903919054026072117853292613609528818928006307 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (2351844796473537630621668800543805110240991765332138505255519434924903919054026072117853292613609528818928006307 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanP6) / (13 : Rat)) = N3.frac (2351844796473537630621668800543805110240991765332138505255519434924903919054026072117853292613609528818928006307) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((439272470234007820778320450166291950093063472335282537199591563823615733886041203294192188020329577404553775902503707252337 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (2351844796473537630621668800543805110240991765332138505255519434924903919054026072117853292613609528818928006307 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanH0) - ((q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanP6) / (13 : Rat))) = N3.frac (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((439272470234007820778320450166291950093063472335282537199591563823615733886041203294192188020329577404553775902503707252337 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (2351844796473537630621668800543805110240991765332138505255519434924903919054026072117853292613609528818928006307 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (107869090694582486392075013180483965953460297815849679774250320571861863278105984528976179407751911750066308608094176459246364766329656808104314669 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanH0) + ((q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanP6) / (13 : Rat))) = N3.frac (107869090694582486392075013180483965953460297815849679774250320571861863278105984528976179407751911750066308608094176459246364766329656808104314669) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2952034457 : Int) * 137438953472 - (369004307 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G007082F02AtanUp - q11EdgeS000G007082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((107869090694582486392075013180483965953460297815849679774250320571861863278105984528976179407751911750066308608094176459246364766329656808104314669 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanH0) + ((q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G007082F02AtanUp - q11EdgeS000G007082F02AtanDown)) = N3.frac (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082F02AtanSeries.lo = N3.frac (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4a4e52ff660aa3e6
  have hBridge52 : q11EdgeS000G007082F02AtanSeries.hi = N3.frac (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_47c7054a85b4647a
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanH0) - ((q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanP6) / (13 : Rat))) = q11EdgeS000G007082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanH0) + ((q11EdgeS000G007082F02AtanDown * q11EdgeS000G007082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G007082F02AtanUp - q11EdgeS000G007082F02AtanDown)) = q11EdgeS000G007082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_05ade71e9d47e677 : q11EdgeS000G007082F02AtanShifted.lo = N3.frac (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3d388f03c8409ac : q11EdgeS000G007082F02AtanShifted.hi = N3.frac (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F02AtanShifted_exact : atanS q11EdgeS000G007082F02AtanReduced = q11EdgeS000G007082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082F02AtanReduced q11EdgeS000G007082F02AtanRatio q11EdgeS000G007082F02AtanIndex q11EdgeS000G007082F02AtanSeries q11EdgeS000G007082F02AtanShifted
    q11EdgeS000G007082F02AtanIndex_exact q11EdgeS000G007082F02AtanRatio_exact q11EdgeS000G007082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F02AtanSeries.lo = N3.frac (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4a4e52ff660aa3e6
  have hBridge5 : q11EdgeS000G007082F02AtanSeries.hi = N3.frac (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_47c7054a85b4647a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082F02AtanSeries.lo) = N3.frac (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082F02AtanSeries.hi) = N3.frac (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082F02AtanShifted.lo = N3.frac (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_05ade71e9d47e677
  have hBridge17 : q11EdgeS000G007082F02AtanShifted.hi = N3.frac (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b3d388f03c8409ac
  have hInt18 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082F02AtanSeries.lo) = q11EdgeS000G007082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082F02AtanSeries.hi) = q11EdgeS000G007082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_31be0db4ad50c7d4 : q11EdgeS000G007082F02AtanPositive.lo = N3.frac (1201665189498226264221298335171810218842269213919033567496672912191499583818326452165691952583962340768066020999588798228794648556631359083781860346969140235341127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad33657bbf14a719 : q11EdgeS000G007082F02AtanPositive.hi = N3.frac (1201665189498923222408007537819008651755837212681106873753367012960423014491448950670903330257459761102133161277850807889538544522127450504358182488329655851938489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G007082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F02AtanPositive_exact : atanP q11EdgeS000G007082F02AtanMagnitude = q11EdgeS000G007082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082F02AtanMagnitude q11EdgeS000G007082F02AtanReduced q11EdgeS000G007082F02AtanShifted q11EdgeS000G007082F02AtanPositive
    q11EdgeS000G007082F02AtanReduced_exact q11EdgeS000G007082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F02AtanMagnitude = N3.frac (24532388787953131996669) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (1 : Int) * 65866021950000000000 < (24532388787953131996669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24466522766003131996668 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082F02AtanShifted.lo = N3.frac (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_05ade71e9d47e677
  have hBridge24 : q11EdgeS000G007082F02AtanShifted.hi = N3.frac (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b3d388f03c8409ac
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (107869090731123167570529937717084737076579900773394071618179162118044593213476404989989582818720969651184031611090323541561387071035087757167871789 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1201665189498226264221298335171810218842269213919033567496672912191499583818326452165691952583962340768066020999588798228794648556631359083781860346969140235341127 : Int) * 100000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082F02AtanShifted.hi) = N3.frac (1201665189498226264221298335171810218842269213919033567496672912191499583818326452165691952583962340768066020999588798228794648556631359083781860346969140235341127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (107869090694582486392075013180481637627111789013595364322137782204802724696258305711855976443511336095186445122282779784486677292896126069378070739 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1201665189498923222408007537819008651755837212681106873753367012960423014491448950670903330257459761102133161277850807889538544522127450504358182488329655851938489 : Int) * 200000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082F02AtanShifted.lo) = N3.frac (1201665189498923222408007537819008651755837212681106873753367012960423014491448950670903330257459761102133161277850807889538544522127450504358182488329655851938489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082F02AtanPositive.lo = N3.frac (1201665189498226264221298335171810218842269213919033567496672912191499583818326452165691952583962340768066020999588798228794648556631359083781860346969140235341127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_31be0db4ad50c7d4
  have hBridge46 : q11EdgeS000G007082F02AtanPositive.hi = N3.frac (1201665189498923222408007537819008651755837212681106873753367012960423014491448950670903330257459761102133161277850807889538544522127450504358182488329655851938489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ad33657bbf14a719
  have hInt47 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (1201665189498226264221298335171810218842269213919033567496672912191499583818326452165691952583962340768066020999588798228794648556631359083781860346969140235341127 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1201665189498226264221298335171810218842269213919033567496672912191499583818326452165691952583962340768066020999588798228794648556631359083781860346969140235341127 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082F02AtanShifted.hi) = q11EdgeS000G007082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (1201665189498923222408007537819008651755837212681106873753367012960423014491448950670903330257459761102133161277850807889538544522127450504358182488329655851938489 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1201665189498923222408007537819008651755837212681106873753367012960423014491448950670903330257459761102133161277850807889538544522127450504358182488329655851938489 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082F02AtanShifted.lo) = q11EdgeS000G007082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082F02AtanValue_exact : atanI q11EdgeS000G007082F02AtanArgument = q11EdgeS000G007082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082F02AtanArgument q11EdgeS000G007082F02AtanMagnitude q11EdgeS000G007082F02AtanPositive q11EdgeS000G007082F02AtanValue
    q11EdgeS000G007082F02AtanMagnitude_exact q11EdgeS000G007082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F02AtanArgument = N3.frac (24532388787953131996669) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (0 : Int) * 65866021950000000000 ≤ (24532388787953131996669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24532388787953131996669 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082F02AtanPositive.lo = N3.frac (1201665189498226264221298335171810218842269213919033567496672912191499583818326452165691952583962340768066020999588798228794648556631359083781860346969140235341127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_31be0db4ad50c7d4
  have hBridge10 : q11EdgeS000G007082F02AtanPositive.hi = N3.frac (1201665189498923222408007537819008651755837212681106873753367012960423014491448950670903330257459761102133161277850807889538544522127450504358182488329655851938489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ad33657bbf14a719
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1724156798815 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) ≤ (1201665189498226264221298335171810218842269213919033567496672912191499583818326452165691952583962340768066020999588798228794648556631359083781860346969140235341127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5048365117568476929940101194457658611583065035094628494368241988723213651516133506362498939443102300399800137066134916861434489609114546091528199138270408343552 rfl
  have hInt13 : (1201665189498226264221298335171810218842269213919033567496672912191499583818326452165691952583962340768066020999588798228794648556631359083781860346969140235341127 : Int) * 1099511627776 < ((1724156798815 : Int)+1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 761265261030022542087873702429467557204618299407695950568233802505496266455035676394843318215005248011393958322645001646714604767296254867130871800861729591656447 rfl
  have hBridge14 : (rdn q11EdgeS000G007082F02AtanPositive.lo) = N3.frac (1724156798815) 1099511627776 := root129_rdn_cert (1724156798815 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1724156798817 : Int)-1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) < (1201665189498923222408007537819008651755837212681106873753367012960423014491448950670903330257459761102133161277850807889538544522127450504358182488329655851938489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5048369330422189292323516444017077745355595528200082367340692005709437658053008347809168232037865813801871982913578431892004436283922823519629058772085415870463 rfl
  have hInt17 : (1201665189498923222408007537819008651755837212681106873753367012960423014491448950670903330257459761102133161277850807889538544522127450504358182488329655851938489 : Int) * 1099511627776 ≤ (1724156798817 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 761265256817168829725490287179908138070845768914590496695261352488510042448498801553396648922410484497991886476797558131684034820621446589702770941227914584129536 rfl
  have hBridge18 : (rup q11EdgeS000G007082F02AtanPositive.hi) = N3.frac (1724156798817) 1099511627776 := root129_rup_cert (1724156798817 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082F02AtanValue.lo = N3.frac (1724156798815) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G007082F02AtanValue.hi = N3.frac (1724156798817) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724156798815 : Int) * 1099511627776 = (1724156798815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082F02AtanPositive.lo) = q11EdgeS000G007082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724156798817 : Int) * 1099511627776 = (1724156798817 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082F02AtanPositive.hi) = q11EdgeS000G007082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082F02 : EV := ⟨⟨((3208338959427 : Rat) / 1099511627776), ((3208338959533 : Rat) / 1099511627776)⟩, ⟨((1748802751581 : Rat) / 1099511627776), ((3497605503205 : Rat) / 2199023255552)⟩, ⟨((1724156798815 : Rat) / 1099511627776), ((1724156798817 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G007082F02AtU_exact : edge q11EdgeS000G007082F02U q11EdgeS000G007082Y = q11EdgeS000G007082F02 := by
  refine q11Edge082_exact q11EdgeS000G007082F02U q11EdgeS000G007082Y q11EdgeS000G007082F02LogArgument q11EdgeS000G007082F02AtanArgument q11EdgeS000G007082F02LogValue q11EdgeS000G007082F02AtanValue q11EdgeS000G007082F02
    q11EdgeS000G007082F02LogArgument_exact q11EdgeS000G007082F02AtanArgument_exact q11EdgeS000G007082F02LogValue_exact q11EdgeS000G007082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F02U = N3.frac (24532388787953131996669) (5000165455763525405000) := rfl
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
  have hInt18 : (0 : Int) * 5000165455763525405000 ≤ (24532388787953131996669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24532388787953131996669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082F02LogValue.lo = N3.frac (1748802751581) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G007082F02LogValue.hi = N3.frac (3497605503205) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1748802751581 : Int) * (1099511627776 : Int) = (1748802751581 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F02LogValue.lo) = N3.frac (1748802751581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497605503205 : Int) * (2199023255552 : Int) = (3497605503205 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F02LogValue.hi) = N3.frac (3497605503205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082F02AtanValue.lo = N3.frac (1724156798815) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G007082F02AtanValue.hi = N3.frac (1724156798817) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1748802751581 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (649291123805 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F02LogValue.lo) - (1 : Rat)) = N3.frac (649291123805) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1099548011883175747795975929856000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24532388787953131996669 : Int) * (649291123805 : Int) * (1099548011883175747795975929856000 : Int) = (3185732457150254183957343705321109 : Int) * 5000165455763525405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F02LogValue.lo) - (1 : Rat))) = N3.frac (3185732457150254183957343705321109) (1099548011883175747795975929856000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (1724156798815 : Int) * (8590218842837310529656061952 : Int) = (177442733681235193733203125 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082F02AtanValue.lo) = N3.frac (177442733681235193733203125) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1099548011883175747795975929856000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1099548011883175747795975929856000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3185732457150254183957343705321109 : Int) * 8590218842837310529656061952 + (177442733681235193733203125 : Int) * 1099548011883175747795975929856000) * (1099548011883175747795975929856000 : Int) = (3208445127061452288755193705321109 : Int) * 1099548011883175747795975929856000 * 8590218842837310529656061952 := rfl
  have hBridge57 : ((q11EdgeS000G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F02AtanValue.lo)) = N3.frac (3208445127061452288755193705321109) (1099548011883175747795975929856000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497605503205 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298582247653 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298582247653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24532388787953131996669 : Int) * (1298582247653 : Int) * (10995480118831757477959759298560000 : Int) = (31857324572557434557455421729067857 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F02LogValue.hi) - (1 : Rat))) = N3.frac (31857324572557434557455421729067857) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (1724156798817 : Int) * (8590218842837310529656061952 : Int) = (177442733681441025051796875 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082F02AtanValue.hi) = N3.frac (177442733681441025051796875) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31857324572557434557455421729067857 : Int) * 8590218842837310529656061952 + (177442733681441025051796875 : Int) * 10995480118831757477959759298560000) * (10995480118831757477959759298560000 : Int) = (32084451271669679069521721729067857 : Int) * 10995480118831757477959759298560000 * 8590218842837310529656061952 := rfl
  have hBridge77 : ((q11EdgeS000G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F02AtanValue.hi)) = N3.frac (32084451271669679069521721729067857) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1099548011883175747795975929856000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3208338959427 : Int) * 1099548011883175747795975929856000 ≤ (3208445127061452288755193705321109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17844219879808219663647411011584 rfl
  have hInt80 : (3208445127061452288755193705321109 : Int) * 1099511627776 < ((3208338959427 : Int)+1) * 1099548011883175747795975929856000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1081703792003367528132328518844415 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F02AtanValue.lo))) = N3.frac (3208338959427) 1099511627776 := root129_rdn_cert (3208338959427 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995480118831757477959759298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3208338959533 : Int)-1) * 10995480118831757477959759298560000 < (32084451271669679069521721729067857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5809520916970758010356159356076031 rfl
  have hInt84 : (32084451271669679069521721729067857 : Int) * 1099511627776 ≤ (3208338959533 : Int) * 10995480118831757477959759298560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5185959201860999467603599942483968 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F02AtanValue.hi))) = N3.frac (3208338959533) 1099511627776 := root129_rup_cert (3208338959533 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082F02.g.lo = N3.frac (3208338959427) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3208338959427 : Int) * 1099511627776 = (3208338959427 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F02AtanValue.lo))) = q11EdgeS000G007082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082F02.g.hi = N3.frac (3208338959533) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3208338959533 : Int) * 1099511627776 = (3208338959533 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F02AtanValue.hi))) = q11EdgeS000G007082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082F02.l.lo = N3.frac (1748802751581) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1748802751581 : Int) * 1099511627776 = (1748802751581 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F02LogValue.lo) = q11EdgeS000G007082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082F02.l.hi = N3.frac (3497605503205) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497605503205 : Int) * 2199023255552 = (3497605503205 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F02LogValue.hi) = q11EdgeS000G007082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082F02.a.lo = N3.frac (1724156798815) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1724156798815 : Int) * 1099511627776 = (1724156798815 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G007082F02AtanValue.lo = q11EdgeS000G007082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082F02.a.hi = N3.frac (1724156798817) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1724156798817 : Int) * 1099511627776 = (1724156798817 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G007082F02AtanValue.hi = q11EdgeS000G007082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082F02_exact : edge (q11EdgeS000G007082X + frequencyEdge 2) q11EdgeS000G007082Y = q11EdgeS000G007082F02 := by
  rw [q11EdgeS000G007082F02U_exact]
  exact q11EdgeS000G007082F02AtU_exact

end Li2Lean.P0.Q11Data
end
