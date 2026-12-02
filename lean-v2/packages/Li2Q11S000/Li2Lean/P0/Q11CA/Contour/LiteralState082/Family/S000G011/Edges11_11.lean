/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G011.Coordinates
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
def q11EdgeS000G011082F02U : Rat := ((6133228527748511426269 : Rat) / 1250097254127377405000)
def q11EdgeS000G011082F02LogArgument : Rat := ((37617129686549897806267870306781252623260361 : Rat) / 1562743144776808804440516743304534025000000)
def q11EdgeS000G011082F02AtanArgument : Rat := ((6133228527748511426269 : Rat) / 25249019025000000000)
theorem q11EdgeS000G011082F02U_exact : q11EdgeS000G011082X + frequencyEdge 2 = q11EdgeS000G011082F02U := by
  have hBridge1 : q11EdgeS000G011082X = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007985392430067913769 : Int) * 2 + (5 : Int) * 1250097254127377405000) * (1250097254127377405000 : Int) = (6133228527748511426269 : Int) * 1250097254127377405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G011082X + frequencyEdge 2) = N3.frac (6133228527748511426269) (1250097254127377405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G011082F02U = N3.frac (6133228527748511426269) (1250097254127377405000) := rfl
  have hInt9 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6133228527748511426269 : Int) * 1250097254127377405000 = (6133228527748511426269 : Int) * 1250097254127377405000 := rfl
  have hBridge12 : (q11EdgeS000G011082X + frequencyEdge 2) = q11EdgeS000G011082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G011082F02LogArgument_exact : q11EdgeS000G011082F02U ^ 2 + q11EdgeS000G011082Y ^ 2 = q11EdgeS000G011082F02LogArgument := by
  have hBridge1 : q11EdgeS000G011082F02U = N3.frac (6133228527748511426269) (1250097254127377405000) := rfl
  have hInt2 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6133228527748511426269 : Int) * (6133228527748511426269 : Int) * (1562743144776808804440516743304534025000000 : Int) = (37616492173588172994317245306781252623260361 : Int) * 1250097254127377405000 * 1250097254127377405000 := rfl
  have hBridge6 : (q11EdgeS000G011082F02U * q11EdgeS000G011082F02U) = N3.frac (37616492173588172994317245306781252623260361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F02U ^ 2) = (q11EdgeS000G011082F02U * q11EdgeS000G011082F02U) := pow_two q11EdgeS000G011082F02U
  have hBridge8 : (q11EdgeS000G011082F02U ^ 2) = N3.frac (37616492173588172994317245306781252623260361) (1562743144776808804440516743304534025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt10 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62509725791072352177620669732181361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5049803805000000 : Int) * (5049803805000000 : Int) * (62509725791072352177620669732181361 : Int) = (25500518468992478025000000000000 : Int) * 250019450825475481 * 250019450825475481 := rfl
  have hBridge14 : (q11EdgeS000G011082Y * q11EdgeS000G011082Y) = N3.frac (25500518468992478025000000000000) (62509725791072352177620669732181361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G011082Y ^ 2) = (q11EdgeS000G011082Y * q11EdgeS000G011082Y) := pow_two q11EdgeS000G011082Y
  have hBridge16 : (q11EdgeS000G011082Y ^ 2) = N3.frac (25500518468992478025000000000000) (62509725791072352177620669732181361) := hBridge15.trans hBridge14
  have hInt17 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62509725791072352177620669732181361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37616492173588172994317245306781252623260361 : Int) * 62509725791072352177620669732181361 + (25500518468992478025000000000000 : Int) * 1562743144776808804440516743304534025000000) * (1562743144776808804440516743304534025000000 : Int) = (37617129686549897806267870306781252623260361 : Int) * 1562743144776808804440516743304534025000000 * 62509725791072352177620669732181361 := rfl
  have hBridge21 : ((q11EdgeS000G011082F02U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = N3.frac (37617129686549897806267870306781252623260361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G011082F02LogArgument = N3.frac (37617129686549897806267870306781252623260361) (1562743144776808804440516743304534025000000) := rfl
  have hInt23 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37617129686549897806267870306781252623260361 : Int) * 1562743144776808804440516743304534025000000 = (37617129686549897806267870306781252623260361 : Int) * 1562743144776808804440516743304534025000000 := rfl
  have hBridge26 : ((q11EdgeS000G011082F02U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = q11EdgeS000G011082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G011082F02AtanArgument_exact : q11EdgeS000G011082F02U / q11EdgeS000G011082Y = q11EdgeS000G011082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G011082F02U = N3.frac (6133228527748511426269) (1250097254127377405000) := rfl
  have hBridge2 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5049803805000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6133228527748511426269 : Int) * 250019450825475481 * (25249019025000000000 : Int) = (6133228527748511426269 : Int) * 1250097254127377405000 * (5049803805000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G011082F02U / q11EdgeS000G011082Y) = N3.frac (6133228527748511426269) (25249019025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G011082F02AtanArgument = N3.frac (6133228527748511426269) (25249019025000000000) := rfl
  have hInt10 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6133228527748511426269 : Int) * 25249019025000000000 = (6133228527748511426269 : Int) * 25249019025000000000 := rfl
  have hBridge13 : (q11EdgeS000G011082F02U / q11EdgeS000G011082Y) = q11EdgeS000G011082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G011082F02LogK : Int := 5
def q11EdgeS000G011082F02LogDown : Rat := ((51692545353 : Rat) / 68719476736)
def q11EdgeS000G011082F02LogUp : Rat := ((827080725649 : Rat) / 1099511627776)
def q11EdgeS000G011082F02LogY : Rat := ((-17026931383 : Rat) / 120412022089)
theorem q11EdgeS000G011082F02LogK_exact : logRed q11EdgeS000G011082F02LogArgument = q11EdgeS000G011082F02LogK := by
  have hBridge1 : q11EdgeS000G011082F02LogArgument = N3.frac (37617129686549897806267870306781252623260361) (1562743144776808804440516743304534025000000) := rfl
  have hInt2 : (1562743144776808804440516743304534025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (337293737699272394951410048459664633973241 : Int) * 37617129686549897806267870306781252623260361 + (-8119070824851885150573823792029749703516762 : Int) * 1562743144776808804440516743304534025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G011082F02LogArgument.num = (37617129686549897806267870306781252623260361 : Int) ∧ q11EdgeS000G011082F02LogArgument.den = (1562743144776808804440516743304534025000000 : Nat) := N3.canonical hInt2 (337293737699272394951410048459664633973241) (-8119070824851885150573823792029749703516762) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37617129686549897806267870306781252623260361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37617129686549897806267870306781252623260361 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37617129686549897806267870306781252623260361 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562743144776808804440516743304534025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562743144776808804440516743304534025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562743144776808804440516743304534025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25003890316428940871048267892872544400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37617129686549897806267870306781252623260361 : Int) * 1 * (25003890316428940871048267892872544400000000 : Int) = (37617129686549897806267870306781252623260361 : Int) * 1562743144776808804440516743304534025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G011082F02LogArgument / pow2z (4 : Int)) = N3.frac (37617129686549897806267870306781252623260361) (25003890316428940871048267892872544400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25003890316428940871048267892872544400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003890316428940871048267892872544399999999 rfl
  have hInt41 : (4 : Int) * 25003890316428940871048267892872544400000000 < (37617129686549897806267870306781252623260361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12835827793933929934610539348853580269781082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G011082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G011082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G011082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37617129686549897806267870306781252623260361 : Int) - (Nat.log2 1562743144776808804440516743304534025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G011082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G011082F02LogDown_exact : rdn (q11EdgeS000G011082F02LogArgument / pow2z q11EdgeS000G011082F02LogK) = q11EdgeS000G011082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G011082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G011082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F02LogArgument = N3.frac (37617129686549897806267870306781252623260361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50007780632857881742096535785745088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37617129686549897806267870306781252623260361 : Int) * 1 * (50007780632857881742096535785745088800000000 : Int) = (37617129686549897806267870306781252623260361 : Int) * 1562743144776808804440516743304534025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F02LogArgument / pow2z q11EdgeS000G011082F02LogK) = N3.frac (37617129686549897806267870306781252623260361) (50007780632857881742096535785745088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50007780632857881742096535785745088800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827080725648 : Int) * 50007780632857881742096535785745088800000000 ≤ (37617129686549897806267870306781252623260361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49273287106664369956863663905072060967387136 rfl
  have hInt18 : (37617129686549897806267870306781252623260361 : Int) * 1099511627776 < ((827080725648 : Int)+1) * 50007780632857881742096535785745088800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734493526193511785232871880673027832612863 rfl
  have hBridge19 : (rdn (q11EdgeS000G011082F02LogArgument / pow2z q11EdgeS000G011082F02LogK)) = N3.frac (827080725648) 1099511627776 := root129_rdn_cert (827080725648 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082F02LogDown = N3.frac (51692545353) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827080725648 : Int) * 68719476736 = (51692545353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G011082F02LogArgument / pow2z q11EdgeS000G011082F02LogK)) = q11EdgeS000G011082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082F02LogUp_exact : rup (q11EdgeS000G011082F02LogArgument / pow2z q11EdgeS000G011082F02LogK) = q11EdgeS000G011082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G011082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G011082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F02LogArgument = N3.frac (37617129686549897806267870306781252623260361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50007780632857881742096535785745088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37617129686549897806267870306781252623260361 : Int) * 1 * (50007780632857881742096535785745088800000000 : Int) = (37617129686549897806267870306781252623260361 : Int) * 1562743144776808804440516743304534025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F02LogArgument / pow2z q11EdgeS000G011082F02LogK) = N3.frac (37617129686549897806267870306781252623260361) (50007780632857881742096535785745088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50007780632857881742096535785745088800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827080725649 : Int)-1) * 50007780632857881742096535785745088800000000 < (37617129686549897806267870306781252623260361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49273287106664369956863663905072060967387135 rfl
  have hInt18 : (37617129686549897806267870306781252623260361 : Int) * 1099511627776 ≤ (827080725649 : Int) * 50007780632857881742096535785745088800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 734493526193511785232871880673027832612864 rfl
  have hBridge19 : (rup (q11EdgeS000G011082F02LogArgument / pow2z q11EdgeS000G011082F02LogK)) = N3.frac (827080725649) 1099511627776 := root129_rup_cert (827080725649 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082F02LogUp = N3.frac (827080725649) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827080725649 : Int) * 1099511627776 = (827080725649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G011082F02LogArgument / pow2z q11EdgeS000G011082F02LogK)) = q11EdgeS000G011082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082F02LogY_exact : logCoordinate q11EdgeS000G011082F02LogDown = q11EdgeS000G011082F02LogY := by
  have hBridge1 : q11EdgeS000G011082F02LogDown = N3.frac (51692545353) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((51692545353 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-17026931383 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082F02LogDown - (1 : Rat)) = N3.frac (-17026931383) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((51692545353 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (120412022089 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G011082F02LogDown + (1 : Rat)) = N3.frac (120412022089) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17026931383 : Int) * 68719476736 * (120412022089 : Int) = (-17026931383 : Int) * 68719476736 * (120412022089 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G011082F02LogDown - (1 : Rat)) / (q11EdgeS000G011082F02LogDown + (1 : Rat))) = N3.frac (-17026931383) (120412022089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G011082F02LogDown = ((q11EdgeS000G011082F02LogDown - (1 : Rat)) / (q11EdgeS000G011082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G011082F02LogDown = N3.frac (-17026931383) (120412022089) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G011082F02LogY = N3.frac (-17026931383) (120412022089) := rfl
  have hInt23 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17026931383 : Int) * 120412022089 = (-17026931383 : Int) * 120412022089 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G011082F02LogDown = q11EdgeS000G011082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G011082F02LogH0 : Rat := ((29028931689909395803083591324971535249015643359113314153059325650265669936185558230765552070329609630849149310684 : Rat) / 28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045)
def q11EdgeS000G011082F02LogH1 : Rat := ((670971556459795288659298020117461939983270527857272505889794519495928468457850411495493551 : Rat) / 1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645)
def q11EdgeS000G011082F02LogH2 : Rat := ((27830256202010761792620976996118604754079147393281743413778778560224 : Rat) / 137161305908196238892443189728389503253742709533513483095718745153245)
def q11EdgeS000G011082F02LogH3 : Rat := ((1921909361725350829761412708974235241198413645 : Rat) / 13244023657380459257155689740268767344548897183)
def q11EdgeS000G011082F02LogH4 : Rat := ((14736259384552052345212 : Rat) / 130491495572056415315289)
def q11EdgeS000G011082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082F02LogP1 : Rat := ((289916392321390292689 : Rat) / 14499055063561823923921)
def q11EdgeS000G011082F02LogP2 : Rat := ((84051514536650292263729436410721086850721 : Rat) / 210222597736197765986598249845535989596014241)
def q11EdgeS000G011082F02LogP3 : Rat := ((24367911863614545356733726316667083564826338639129411440678769 : Rat) / 3048029020182138642054293105075322294527615767411410735460416558961)
def q11EdgeS000G011082F02LogP4 : Rat := ((7064657095904735394611429020121888550228206090698147466651142230549502729738219841 : Rat) / 44193540598955222084589053200024928131444677317580283583493574801439120799271673474806081)
def q11EdgeS000G011082F02LogP5 : Rat := ((2048159898232411073120685395213098414909794518060912707848329572816838476932328800419504611048817042449 : Rat) / 640764578598006753667117369538735605202034304983687936677320918552597403531584619292613049056757908361972163601)
def q11EdgeS000G011082F02LogP6 : Rat := ((593795128592886504946784338883697223379391971232019470178782224883813276906334050264228991275845225744289336547895447355361 : Rat) / 9290480907872488133322930084640365188006032863092988323890920863897652628746272375846159841296279908111498331242615100435487989399521)
theorem q11EdgeS000G011082F02LogH6_exact : hsum (q11EdgeS000G011082F02LogY ^ 2) 6 0 = q11EdgeS000G011082F02LogH6 := by
  have hBridge1 : q11EdgeS000G011082F02LogY = N3.frac (-17026931383) (120412022089) := rfl
  have hInt2 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17026931383 : Int) * (-17026931383 : Int) * (14499055063561823923921 : Int) = (289916392321390292689 : Int) * 120412022089 * 120412022089 := rfl
  have hBridge6 : (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) = N3.frac (289916392321390292689) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F02LogY ^ 2) = (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) := pow_two q11EdgeS000G011082F02LogY
  have hBridge8 : (q11EdgeS000G011082F02LogY ^ 2) = N3.frac (289916392321390292689) (14499055063561823923921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G011082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G011082F02LogH5_exact : hsum (q11EdgeS000G011082F02LogY ^ 2) 5 1 = q11EdgeS000G011082F02LogH5 := by
  have hBridge1 : q11EdgeS000G011082F02LogY = N3.frac (-17026931383) (120412022089) := rfl
  have hInt2 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17026931383 : Int) * (-17026931383 : Int) * (14499055063561823923921 : Int) = (289916392321390292689 : Int) * 120412022089 * 120412022089 := rfl
  have hBridge6 : (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) = N3.frac (289916392321390292689) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F02LogY ^ 2) = (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) := pow_two q11EdgeS000G011082F02LogY
  have hBridge8 : (q11EdgeS000G011082F02LogY ^ 2) = N3.frac (289916392321390292689) (14499055063561823923921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (289916392321390292689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14499055063561823923921 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH6)) = q11EdgeS000G011082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F02LogY ^ 2) 5 0 q11EdgeS000G011082F02LogH6 q11EdgeS000G011082F02LogH5 q11EdgeS000G011082F02LogH6_exact hBridge32
theorem q11EdgeS000G011082F02LogH4_exact : hsum (q11EdgeS000G011082F02LogY ^ 2) 4 2 = q11EdgeS000G011082F02LogH4 := by
  have hBridge1 : q11EdgeS000G011082F02LogY = N3.frac (-17026931383) (120412022089) := rfl
  have hInt2 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17026931383 : Int) * (-17026931383 : Int) * (14499055063561823923921 : Int) = (289916392321390292689 : Int) * 120412022089 * 120412022089 := rfl
  have hBridge6 : (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) = N3.frac (289916392321390292689) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F02LogY ^ 2) = (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) := pow_two q11EdgeS000G011082F02LogY
  have hBridge8 : (q11EdgeS000G011082F02LogY ^ 2) = N3.frac (289916392321390292689) (14499055063561823923921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F02LogH4 = N3.frac (14736259384552052345212) (130491495572056415315289) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (289916392321390292689 : Int) * (1 : Int) * (14499055063561823923921 : Int) = (26356035665580935699 : Int) * 14499055063561823923921 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH5) = N3.frac (26356035665580935699) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130491495572056415315289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14499055063561823923921 + (26356035665580935699 : Int) * 9) * (130491495572056415315289 : Int) = (14736259384552052345212 : Int) * 9 * 14499055063561823923921 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH5)) = N3.frac (14736259384552052345212) (130491495572056415315289) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130491495572056415315289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130491495572056415315289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14736259384552052345212 : Int) * 130491495572056415315289 = (14736259384552052345212 : Int) * 130491495572056415315289 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH5)) = q11EdgeS000G011082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F02LogY ^ 2) 4 1 q11EdgeS000G011082F02LogH5 q11EdgeS000G011082F02LogH4 q11EdgeS000G011082F02LogH5_exact hBridge32
theorem q11EdgeS000G011082F02LogH3_exact : hsum (q11EdgeS000G011082F02LogY ^ 2) 3 3 = q11EdgeS000G011082F02LogH3 := by
  have hBridge1 : q11EdgeS000G011082F02LogY = N3.frac (-17026931383) (120412022089) := rfl
  have hInt2 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17026931383 : Int) * (-17026931383 : Int) * (14499055063561823923921 : Int) = (289916392321390292689 : Int) * 120412022089 * 120412022089 := rfl
  have hBridge6 : (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) = N3.frac (289916392321390292689) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F02LogY ^ 2) = (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) := pow_two q11EdgeS000G011082F02LogY
  have hBridge8 : (q11EdgeS000G011082F02LogY ^ 2) = N3.frac (289916392321390292689) (14499055063561823923921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F02LogH3 = N3.frac (1921909361725350829761412708974235241198413645) (13244023657380459257155689740268767344548897183) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F02LogH4 = N3.frac (14736259384552052345212) (130491495572056415315289) := rfl
  have hInt19 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130491495572056415315289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1892003379625779893879384248609823906364128169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (289916392321390292689 : Int) * (14736259384552052345212 : Int) * (1892003379625779893879384248609823906364128169 : Int) = (4272283157081562268861208623487333547755068 : Int) * 14499055063561823923921 * 130491495572056415315289 := rfl
  have hBridge23 : ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH4) = N3.frac (4272283157081562268861208623487333547755068) (1892003379625779893879384248609823906364128169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1892003379625779893879384248609823906364128169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13244023657380459257155689740268767344548897183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1892003379625779893879384248609823906364128169 + (4272283157081562268861208623487333547755068 : Int) * 7) * (13244023657380459257155689740268767344548897183 : Int) = (1921909361725350829761412708974235241198413645 : Int) * 7 * 1892003379625779893879384248609823906364128169 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH4)) = N3.frac (1921909361725350829761412708974235241198413645) (13244023657380459257155689740268767344548897183) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13244023657380459257155689740268767344548897183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13244023657380459257155689740268767344548897183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1921909361725350829761412708974235241198413645 : Int) * 13244023657380459257155689740268767344548897183 = (1921909361725350829761412708974235241198413645 : Int) * 13244023657380459257155689740268767344548897183 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH4)) = q11EdgeS000G011082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F02LogY ^ 2) 3 2 q11EdgeS000G011082F02LogH4 q11EdgeS000G011082F02LogH3 q11EdgeS000G011082F02LogH4_exact hBridge32
theorem q11EdgeS000G011082F02LogH2_exact : hsum (q11EdgeS000G011082F02LogY ^ 2) 2 4 = q11EdgeS000G011082F02LogH2 := by
  have hBridge1 : q11EdgeS000G011082F02LogY = N3.frac (-17026931383) (120412022089) := rfl
  have hInt2 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17026931383 : Int) * (-17026931383 : Int) * (14499055063561823923921 : Int) = (289916392321390292689 : Int) * 120412022089 * 120412022089 := rfl
  have hBridge6 : (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) = N3.frac (289916392321390292689) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F02LogY ^ 2) = (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) := pow_two q11EdgeS000G011082F02LogY
  have hBridge8 : (q11EdgeS000G011082F02LogY ^ 2) = N3.frac (289916392321390292689) (14499055063561823923921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F02LogH2 = N3.frac (27830256202010761792620976996118604754079147393281743413778778560224) (137161305908196238892443189728389503253742709533513483095718745153245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F02LogH3 = N3.frac (1921909361725350829761412708974235241198413645) (13244023657380459257155689740268767344548897183) := rfl
  have hInt19 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13244023657380459257155689740268767344548897183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27432261181639247778488637945677900650748541906702696619143749030649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (289916392321390292689 : Int) * (1921909361725350829761412708974235241198413645 : Int) * (27432261181639247778488637945677900650748541906702696619143749030649 : Int) = (79599004074302802826467810088140820666121097315809358927005905915 : Int) * 14499055063561823923921 * 13244023657380459257155689740268767344548897183 := rfl
  have hBridge23 : ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH3) = N3.frac (79599004074302802826467810088140820666121097315809358927005905915) (27432261181639247778488637945677900650748541906702696619143749030649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27432261181639247778488637945677900650748541906702696619143749030649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137161305908196238892443189728389503253742709533513483095718745153245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27432261181639247778488637945677900650748541906702696619143749030649 + (79599004074302802826467810088140820666121097315809358927005905915 : Int) * 5) * (137161305908196238892443189728389503253742709533513483095718745153245 : Int) = (27830256202010761792620976996118604754079147393281743413778778560224 : Int) * 5 * 27432261181639247778488637945677900650748541906702696619143749030649 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH3)) = N3.frac (27830256202010761792620976996118604754079147393281743413778778560224) (137161305908196238892443189728389503253742709533513483095718745153245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137161305908196238892443189728389503253742709533513483095718745153245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137161305908196238892443189728389503253742709533513483095718745153245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27830256202010761792620976996118604754079147393281743413778778560224 : Int) * 137161305908196238892443189728389503253742709533513483095718745153245 = (27830256202010761792620976996118604754079147393281743413778778560224 : Int) * 137161305908196238892443189728389503253742709533513483095718745153245 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH3)) = q11EdgeS000G011082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F02LogY ^ 2) 2 3 q11EdgeS000G011082F02LogH3 q11EdgeS000G011082F02LogH2 q11EdgeS000G011082F02LogH3_exact hBridge32
theorem q11EdgeS000G011082F02LogH1_exact : hsum (q11EdgeS000G011082F02LogY ^ 2) 1 5 = q11EdgeS000G011082F02LogH1 := by
  have hBridge1 : q11EdgeS000G011082F02LogY = N3.frac (-17026931383) (120412022089) := rfl
  have hInt2 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17026931383 : Int) * (-17026931383 : Int) * (14499055063561823923921 : Int) = (289916392321390292689 : Int) * 120412022089 * 120412022089 := rfl
  have hBridge6 : (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) = N3.frac (289916392321390292689) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F02LogY ^ 2) = (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) := pow_two q11EdgeS000G011082F02LogY
  have hBridge8 : (q11EdgeS000G011082F02LogY ^ 2) = N3.frac (289916392321390292689) (14499055063561823923921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F02LogH1 = N3.frac (670971556459795288659298020117461939983270527857272505889794519495928468457850411495493551) (1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F02LogH2 = N3.frac (27830256202010761792620976996118604754079147393281743413778778560224) (137161305908196238892443189728389503253742709533513483095718745153245) := rfl
  have hInt19 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (137161305908196238892443189728389503253742709533513483095718745153245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (289916392321390292689 : Int) * (27830256202010761792620976996118604754079147393281743413778778560224 : Int) * (1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645 : Int) = (8068447475466957390462222117088018011600368093568252137390897474341656468775309373402336 : Int) * 14499055063561823923921 * 137161305908196238892443189728389503253742709533513483095718745153245 := rfl
  have hBridge23 : ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH2) = N3.frac (8068447475466957390462222117088018011600368093568252137390897474341656468775309373402336) (1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645 + (8068447475466957390462222117088018011600368093568252137390897474341656468775309373402336 : Int) * 3) * (1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645 : Int) = (670971556459795288659298020117461939983270527857272505889794519495928468457850411495493551 : Int) * 3 * 1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH2)) = N3.frac (670971556459795288659298020117461939983270527857272505889794519495928468457850411495493551) (1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (670971556459795288659298020117461939983270527857272505889794519495928468457850411495493551 : Int) * 1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645 = (670971556459795288659298020117461939983270527857272505889794519495928468457850411495493551 : Int) * 1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH2)) = q11EdgeS000G011082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F02LogY ^ 2) 1 4 q11EdgeS000G011082F02LogH2 q11EdgeS000G011082F02LogH1 q11EdgeS000G011082F02LogH2_exact hBridge32
theorem q11EdgeS000G011082F02LogH0_exact : hsum (q11EdgeS000G011082F02LogY ^ 2) 0 6 = q11EdgeS000G011082F02LogH0 := by
  have hBridge1 : q11EdgeS000G011082F02LogY = N3.frac (-17026931383) (120412022089) := rfl
  have hInt2 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17026931383 : Int) * (-17026931383 : Int) * (14499055063561823923921 : Int) = (289916392321390292689 : Int) * 120412022089 * 120412022089 := rfl
  have hBridge6 : (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) = N3.frac (289916392321390292689) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F02LogY ^ 2) = (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) := pow_two q11EdgeS000G011082F02LogY
  have hBridge8 : (q11EdgeS000G011082F02LogY ^ 2) = N3.frac (289916392321390292689) (14499055063561823923921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F02LogH0 = N3.frac (29028931689909395803083591324971535249015643359113314153059325650265669936185558230765552070329609630849149310684) (28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F02LogH1 = N3.frac (670971556459795288659298020117461939983270527857272505889794519495928468457850411495493551) (1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645) := rfl
  have hInt19 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (289916392321390292689 : Int) * (670971556459795288659298020117461939983270527857272505889794519495928468457850411495493551 : Int) * (28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045 : Int) = (194525652999091888063309695728433014924099634847357002579884315398786777264250362597964862775503754560401948639 : Int) * 14499055063561823923921 * 1988709326952984993806507394001121765915010479291112761257210866064760435967225306366273645 := rfl
  have hBridge23 : ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH1) = N3.frac (194525652999091888063309695728433014924099634847357002579884315398786777264250362597964862775503754560401948639) (28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045 + (194525652999091888063309695728433014924099634847357002579884315398786777264250362597964862775503754560401948639 : Int) * 1) * (28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045 : Int) = (29028931689909395803083591324971535249015643359113314153059325650265669936185558230765552070329609630849149310684 : Int) * 1 * 28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH1)) = N3.frac (29028931689909395803083591324971535249015643359113314153059325650265669936185558230765552070329609630849149310684) (28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29028931689909395803083591324971535249015643359113314153059325650265669936185558230765552070329609630849149310684 : Int) * 28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045 = (29028931689909395803083591324971535249015643359113314153059325650265669936185558230765552070329609630849149310684 : Int) * 28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082F02LogY ^ 2) * q11EdgeS000G011082F02LogH1)) = q11EdgeS000G011082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F02LogY ^ 2) 0 5 q11EdgeS000G011082F02LogH1 q11EdgeS000G011082F02LogH0 q11EdgeS000G011082F02LogH1_exact hBridge32
theorem q11EdgeS000G011082F02LogP0_exact : (q11EdgeS000G011082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G011082F02LogP0 := by
  have hBridge1 : q11EdgeS000G011082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G011082F02LogP1_exact : (q11EdgeS000G011082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G011082F02LogP1 := by
  have hBridge1 : q11EdgeS000G011082F02LogP1 = N3.frac (289916392321390292689) (14499055063561823923921) := rfl
  have hBridge2 : q11EdgeS000G011082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082F02LogY = N3.frac (-17026931383) (120412022089) := rfl
  have hInt4 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17026931383 : Int) * (-17026931383 : Int) * (14499055063561823923921 : Int) = (289916392321390292689 : Int) * 120412022089 * 120412022089 := rfl
  have hBridge8 : (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) = N3.frac (289916392321390292689) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F02LogY ^ 2) = (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) := pow_two q11EdgeS000G011082F02LogY
  have hBridge10 : (q11EdgeS000G011082F02LogY ^ 2) = N3.frac (289916392321390292689) (14499055063561823923921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (289916392321390292689 : Int) * (14499055063561823923921 : Int) = (289916392321390292689 : Int) * 1 * 14499055063561823923921 := rfl
  have hBridge15 : (q11EdgeS000G011082F02LogP0 * (q11EdgeS000G011082F02LogY ^ 2)) = N3.frac (289916392321390292689) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (289916392321390292689 : Int) * 14499055063561823923921 = (289916392321390292689 : Int) * 14499055063561823923921 := rfl
  have hBridge19 : (q11EdgeS000G011082F02LogP0 * (q11EdgeS000G011082F02LogY ^ 2)) = q11EdgeS000G011082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F02LogY ^ 2) 0 q11EdgeS000G011082F02LogP0 q11EdgeS000G011082F02LogP1 q11EdgeS000G011082F02LogP0_exact hBridge19
theorem q11EdgeS000G011082F02LogP2_exact : (q11EdgeS000G011082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G011082F02LogP2 := by
  have hBridge1 : q11EdgeS000G011082F02LogP2 = N3.frac (84051514536650292263729436410721086850721) (210222597736197765986598249845535989596014241) := rfl
  have hBridge2 : q11EdgeS000G011082F02LogP1 = N3.frac (289916392321390292689) (14499055063561823923921) := rfl
  have hBridge3 : q11EdgeS000G011082F02LogY = N3.frac (-17026931383) (120412022089) := rfl
  have hInt4 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17026931383 : Int) * (-17026931383 : Int) * (14499055063561823923921 : Int) = (289916392321390292689 : Int) * 120412022089 * 120412022089 := rfl
  have hBridge8 : (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) = N3.frac (289916392321390292689) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F02LogY ^ 2) = (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) := pow_two q11EdgeS000G011082F02LogY
  have hBridge10 : (q11EdgeS000G011082F02LogY ^ 2) = N3.frac (289916392321390292689) (14499055063561823923921) := hBridge9.trans hBridge8
  have hInt11 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210222597736197765986598249845535989596014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (289916392321390292689 : Int) * (289916392321390292689 : Int) * (210222597736197765986598249845535989596014241 : Int) = (84051514536650292263729436410721086850721 : Int) * 14499055063561823923921 * 14499055063561823923921 := rfl
  have hBridge15 : (q11EdgeS000G011082F02LogP1 * (q11EdgeS000G011082F02LogY ^ 2)) = N3.frac (84051514536650292263729436410721086850721) (210222597736197765986598249845535989596014241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210222597736197765986598249845535989596014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210222597736197765986598249845535989596014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84051514536650292263729436410721086850721 : Int) * 210222597736197765986598249845535989596014241 = (84051514536650292263729436410721086850721 : Int) * 210222597736197765986598249845535989596014241 := rfl
  have hBridge19 : (q11EdgeS000G011082F02LogP1 * (q11EdgeS000G011082F02LogY ^ 2)) = q11EdgeS000G011082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F02LogY ^ 2) 1 q11EdgeS000G011082F02LogP1 q11EdgeS000G011082F02LogP2 q11EdgeS000G011082F02LogP1_exact hBridge19
theorem q11EdgeS000G011082F02LogP3_exact : (q11EdgeS000G011082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G011082F02LogP3 := by
  have hBridge1 : q11EdgeS000G011082F02LogP3 = N3.frac (24367911863614545356733726316667083564826338639129411440678769) (3048029020182138642054293105075322294527615767411410735460416558961) := rfl
  have hBridge2 : q11EdgeS000G011082F02LogP2 = N3.frac (84051514536650292263729436410721086850721) (210222597736197765986598249845535989596014241) := rfl
  have hBridge3 : q11EdgeS000G011082F02LogY = N3.frac (-17026931383) (120412022089) := rfl
  have hInt4 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17026931383 : Int) * (-17026931383 : Int) * (14499055063561823923921 : Int) = (289916392321390292689 : Int) * 120412022089 * 120412022089 := rfl
  have hBridge8 : (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) = N3.frac (289916392321390292689) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F02LogY ^ 2) = (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) := pow_two q11EdgeS000G011082F02LogY
  have hBridge10 : (q11EdgeS000G011082F02LogY ^ 2) = N3.frac (289916392321390292689) (14499055063561823923921) := hBridge9.trans hBridge8
  have hInt11 : (210222597736197765986598249845535989596014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3048029020182138642054293105075322294527615767411410735460416558961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84051514536650292263729436410721086850721 : Int) * (289916392321390292689 : Int) * (3048029020182138642054293105075322294527615767411410735460416558961 : Int) = (24367911863614545356733726316667083564826338639129411440678769 : Int) * 210222597736197765986598249845535989596014241 * 14499055063561823923921 := rfl
  have hBridge15 : (q11EdgeS000G011082F02LogP2 * (q11EdgeS000G011082F02LogY ^ 2)) = N3.frac (24367911863614545356733726316667083564826338639129411440678769) (3048029020182138642054293105075322294527615767411410735460416558961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3048029020182138642054293105075322294527615767411410735460416558961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3048029020182138642054293105075322294527615767411410735460416558961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24367911863614545356733726316667083564826338639129411440678769 : Int) * 3048029020182138642054293105075322294527615767411410735460416558961 = (24367911863614545356733726316667083564826338639129411440678769 : Int) * 3048029020182138642054293105075322294527615767411410735460416558961 := rfl
  have hBridge19 : (q11EdgeS000G011082F02LogP2 * (q11EdgeS000G011082F02LogY ^ 2)) = q11EdgeS000G011082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F02LogY ^ 2) 2 q11EdgeS000G011082F02LogP2 q11EdgeS000G011082F02LogP3 q11EdgeS000G011082F02LogP2_exact hBridge19
theorem q11EdgeS000G011082F02LogP4_exact : (q11EdgeS000G011082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G011082F02LogP4 := by
  have hBridge1 : q11EdgeS000G011082F02LogP4 = N3.frac (7064657095904735394611429020121888550228206090698147466651142230549502729738219841) (44193540598955222084589053200024928131444677317580283583493574801439120799271673474806081) := rfl
  have hBridge2 : q11EdgeS000G011082F02LogP3 = N3.frac (24367911863614545356733726316667083564826338639129411440678769) (3048029020182138642054293105075322294527615767411410735460416558961) := rfl
  have hBridge3 : q11EdgeS000G011082F02LogY = N3.frac (-17026931383) (120412022089) := rfl
  have hInt4 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17026931383 : Int) * (-17026931383 : Int) * (14499055063561823923921 : Int) = (289916392321390292689 : Int) * 120412022089 * 120412022089 := rfl
  have hBridge8 : (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) = N3.frac (289916392321390292689) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F02LogY ^ 2) = (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) := pow_two q11EdgeS000G011082F02LogY
  have hBridge10 : (q11EdgeS000G011082F02LogY ^ 2) = N3.frac (289916392321390292689) (14499055063561823923921) := hBridge9.trans hBridge8
  have hInt11 : (3048029020182138642054293105075322294527615767411410735460416558961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44193540598955222084589053200024928131444677317580283583493574801439120799271673474806081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24367911863614545356733726316667083564826338639129411440678769 : Int) * (289916392321390292689 : Int) * (44193540598955222084589053200024928131444677317580283583493574801439120799271673474806081 : Int) = (7064657095904735394611429020121888550228206090698147466651142230549502729738219841 : Int) * 3048029020182138642054293105075322294527615767411410735460416558961 * 14499055063561823923921 := rfl
  have hBridge15 : (q11EdgeS000G011082F02LogP3 * (q11EdgeS000G011082F02LogY ^ 2)) = N3.frac (7064657095904735394611429020121888550228206090698147466651142230549502729738219841) (44193540598955222084589053200024928131444677317580283583493574801439120799271673474806081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44193540598955222084589053200024928131444677317580283583493574801439120799271673474806081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44193540598955222084589053200024928131444677317580283583493574801439120799271673474806081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7064657095904735394611429020121888550228206090698147466651142230549502729738219841 : Int) * 44193540598955222084589053200024928131444677317580283583493574801439120799271673474806081 = (7064657095904735394611429020121888550228206090698147466651142230549502729738219841 : Int) * 44193540598955222084589053200024928131444677317580283583493574801439120799271673474806081 := rfl
  have hBridge19 : (q11EdgeS000G011082F02LogP3 * (q11EdgeS000G011082F02LogY ^ 2)) = q11EdgeS000G011082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F02LogY ^ 2) 3 q11EdgeS000G011082F02LogP3 q11EdgeS000G011082F02LogP4 q11EdgeS000G011082F02LogP3_exact hBridge19
theorem q11EdgeS000G011082F02LogP5_exact : (q11EdgeS000G011082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G011082F02LogP5 := by
  have hBridge1 : q11EdgeS000G011082F02LogP5 = N3.frac (2048159898232411073120685395213098414909794518060912707848329572816838476932328800419504611048817042449) (640764578598006753667117369538735605202034304983687936677320918552597403531584619292613049056757908361972163601) := rfl
  have hBridge2 : q11EdgeS000G011082F02LogP4 = N3.frac (7064657095904735394611429020121888550228206090698147466651142230549502729738219841) (44193540598955222084589053200024928131444677317580283583493574801439120799271673474806081) := rfl
  have hBridge3 : q11EdgeS000G011082F02LogY = N3.frac (-17026931383) (120412022089) := rfl
  have hInt4 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17026931383 : Int) * (-17026931383 : Int) * (14499055063561823923921 : Int) = (289916392321390292689 : Int) * 120412022089 * 120412022089 := rfl
  have hBridge8 : (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) = N3.frac (289916392321390292689) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F02LogY ^ 2) = (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) := pow_two q11EdgeS000G011082F02LogY
  have hBridge10 : (q11EdgeS000G011082F02LogY ^ 2) = N3.frac (289916392321390292689) (14499055063561823923921) := hBridge9.trans hBridge8
  have hInt11 : (44193540598955222084589053200024928131444677317580283583493574801439120799271673474806081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (640764578598006753667117369538735605202034304983687936677320918552597403531584619292613049056757908361972163601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7064657095904735394611429020121888550228206090698147466651142230549502729738219841 : Int) * (289916392321390292689 : Int) * (640764578598006753667117369538735605202034304983687936677320918552597403531584619292613049056757908361972163601 : Int) = (2048159898232411073120685395213098414909794518060912707848329572816838476932328800419504611048817042449 : Int) * 44193540598955222084589053200024928131444677317580283583493574801439120799271673474806081 * 14499055063561823923921 := rfl
  have hBridge15 : (q11EdgeS000G011082F02LogP4 * (q11EdgeS000G011082F02LogY ^ 2)) = N3.frac (2048159898232411073120685395213098414909794518060912707848329572816838476932328800419504611048817042449) (640764578598006753667117369538735605202034304983687936677320918552597403531584619292613049056757908361972163601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (640764578598006753667117369538735605202034304983687936677320918552597403531584619292613049056757908361972163601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (640764578598006753667117369538735605202034304983687936677320918552597403531584619292613049056757908361972163601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2048159898232411073120685395213098414909794518060912707848329572816838476932328800419504611048817042449 : Int) * 640764578598006753667117369538735605202034304983687936677320918552597403531584619292613049056757908361972163601 = (2048159898232411073120685395213098414909794518060912707848329572816838476932328800419504611048817042449 : Int) * 640764578598006753667117369538735605202034304983687936677320918552597403531584619292613049056757908361972163601 := rfl
  have hBridge19 : (q11EdgeS000G011082F02LogP4 * (q11EdgeS000G011082F02LogY ^ 2)) = q11EdgeS000G011082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F02LogY ^ 2) 4 q11EdgeS000G011082F02LogP4 q11EdgeS000G011082F02LogP5 q11EdgeS000G011082F02LogP4_exact hBridge19
theorem q11EdgeS000G011082F02LogP6_exact : (q11EdgeS000G011082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G011082F02LogP6 := by
  have hBridge1 : q11EdgeS000G011082F02LogP6 = N3.frac (593795128592886504946784338883697223379391971232019470178782224883813276906334050264228991275845225744289336547895447355361) (9290480907872488133322930084640365188006032863092988323890920863897652628746272375846159841296279908111498331242615100435487989399521) := rfl
  have hBridge2 : q11EdgeS000G011082F02LogP5 = N3.frac (2048159898232411073120685395213098414909794518060912707848329572816838476932328800419504611048817042449) (640764578598006753667117369538735605202034304983687936677320918552597403531584619292613049056757908361972163601) := rfl
  have hBridge3 : q11EdgeS000G011082F02LogY = N3.frac (-17026931383) (120412022089) := rfl
  have hInt4 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17026931383 : Int) * (-17026931383 : Int) * (14499055063561823923921 : Int) = (289916392321390292689 : Int) * 120412022089 * 120412022089 := rfl
  have hBridge8 : (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) = N3.frac (289916392321390292689) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F02LogY ^ 2) = (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) := pow_two q11EdgeS000G011082F02LogY
  have hBridge10 : (q11EdgeS000G011082F02LogY ^ 2) = N3.frac (289916392321390292689) (14499055063561823923921) := hBridge9.trans hBridge8
  have hInt11 : (640764578598006753667117369538735605202034304983687936677320918552597403531584619292613049056757908361972163601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9290480907872488133322930084640365188006032863092988323890920863897652628746272375846159841296279908111498331242615100435487989399521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2048159898232411073120685395213098414909794518060912707848329572816838476932328800419504611048817042449 : Int) * (289916392321390292689 : Int) * (9290480907872488133322930084640365188006032863092988323890920863897652628746272375846159841296279908111498331242615100435487989399521 : Int) = (593795128592886504946784338883697223379391971232019470178782224883813276906334050264228991275845225744289336547895447355361 : Int) * 640764578598006753667117369538735605202034304983687936677320918552597403531584619292613049056757908361972163601 * 14499055063561823923921 := rfl
  have hBridge15 : (q11EdgeS000G011082F02LogP5 * (q11EdgeS000G011082F02LogY ^ 2)) = N3.frac (593795128592886504946784338883697223379391971232019470178782224883813276906334050264228991275845225744289336547895447355361) (9290480907872488133322930084640365188006032863092988323890920863897652628746272375846159841296279908111498331242615100435487989399521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9290480907872488133322930084640365188006032863092988323890920863897652628746272375846159841296279908111498331242615100435487989399521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9290480907872488133322930084640365188006032863092988323890920863897652628746272375846159841296279908111498331242615100435487989399521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (593795128592886504946784338883697223379391971232019470178782224883813276906334050264228991275845225744289336547895447355361 : Int) * 9290480907872488133322930084640365188006032863092988323890920863897652628746272375846159841296279908111498331242615100435487989399521 = (593795128592886504946784338883697223379391971232019470178782224883813276906334050264228991275845225744289336547895447355361 : Int) * 9290480907872488133322930084640365188006032863092988323890920863897652628746272375846159841296279908111498331242615100435487989399521 := rfl
  have hBridge19 : (q11EdgeS000G011082F02LogP5 * (q11EdgeS000G011082F02LogY ^ 2)) = q11EdgeS000G011082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F02LogY ^ 2) 5 q11EdgeS000G011082F02LogP5 q11EdgeS000G011082F02LogP6 q11EdgeS000G011082F02LogP5_exact hBridge19
def q11EdgeS000G011082F02LogPositive : QI := ⟨((874391245497 : Rat) / 274877906944), ((3497564982031 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082F02LogPositive_exact : logPos q11EdgeS000G011082F02LogArgument q11EdgeS000G011082F02LogK = q11EdgeS000G011082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G011082F02LogArgument q11EdgeS000G011082F02LogK q11EdgeS000G011082F02LogDown q11EdgeS000G011082F02LogUp q11EdgeS000G011082F02LogY q11EdgeS000G011082F02LogH0 q11EdgeS000G011082F02LogP6 q11EdgeS000G011082F02LogPositive
    q11EdgeS000G011082F02LogDown_exact q11EdgeS000G011082F02LogUp_exact q11EdgeS000G011082F02LogY_exact q11EdgeS000G011082F02LogH0_exact q11EdgeS000G011082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F02LogDown = N3.frac (51692545353) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G011082F02LogUp = N3.frac (827080725649) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G011082F02LogY = N3.frac (-17026931383) (120412022089) := rfl
  have hBridge7 : q11EdgeS000G011082F02LogH0 = N3.frac (29028931689909395803083591324971535249015643359113314153059325650265669936185558230765552070329609630849149310684) (28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045) := rfl
  have hBridge8 : q11EdgeS000G011082F02LogP6 = N3.frac (593795128592886504946784338883697223379391971232019470178782224883813276906334050264228991275845225744289336547895447355361) (9290480907872488133322930084640365188006032863092988323890920863897652628746272375846159841296279908111498331242615100435487989399521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (51692545353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51692545352 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G011082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (120412022089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120412022088 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17026931383 : Int) * 1 < (0 : Int) * 120412022089 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17026931382 rfl
  have hBridge16 : q11EdgeS000G011082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G011082F02LogY) = N3.frac (17026931383) (120412022089) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17026931383) (120412022089))
  have hInt18 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3472009136639638464327125330423421334562316211774421757714257986954370780806614620434565010789838824438325348700703020212005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17026931383 : Int) * (29028931689909395803083591324971535249015643359113314153059325650265669936185558230765552070329609630849149310684 : Int) * (3472009136639638464327125330423421334562316211774421757714257986954370780806614620434565010789838824438325348700703020212005 : Int) = (-494273628005881515826092489303504385113155177769222027805863897375325417723957488750795934661615853377644425336938216795972 : Int) * 120412022089 * 28834406036910303915020281629243102234091543724265957150479441334866883158921307868167587207554105876288747362045 := rfl
  have hBridge22 : (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogH0) = N3.frac (-494273628005881515826092489303504385113155177769222027805863897375325417723957488750795934661615853377644425336938216795972) (3472009136639638464327125330423421334562316211774421757714257986954370780806614620434565010789838824438325348700703020212005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3472009136639638464327125330423421334562316211774421757714257986954370780806614620434565010789838824438325348700703020212005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3472009136639638464327125330423421334562316211774421757714257986954370780806614620434565010789838824438325348700703020212005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-494273628005881515826092489303504385113155177769222027805863897375325417723957488750795934661615853377644425336938216795972 : Int) * (3472009136639638464327125330423421334562316211774421757714257986954370780806614620434565010789838824438325348700703020212005 : Int) = (-988547256011763031652184978607008770226310355538444055611727794750650835447914977501591869323231706755288850673876433591944 : Int) * 1 * 3472009136639638464327125330423421334562316211774421757714257986954370780806614620434565010789838824438325348700703020212005 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogH0)) = N3.frac (-988547256011763031652184978607008770226310355538444055611727794750650835447914977501591869323231706755288850673876433591944) (3472009136639638464327125330423421334562316211774421757714257986954370780806614620434565010789838824438325348700703020212005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9290480907872488133322930084640365188006032863092988323890920863897652628746272375846159841296279908111498331242615100435487989399521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1118685592296174815105071034321918292639209066976012822917372649490195110967845065696798308875992390689048627336472408291762933299069320498019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17026931383 : Int) * (593795128592886504946784338883697223379391971232019470178782224883813276906334050264228991275845225744289336547895447355361 : Int) * (1118685592296174815105071034321918292639209066976012822917372649490195110967845065696798308875992390689048627336472408291762933299069320498019369 : Int) = (10110508910110739861635587004671731439828530470428705491254139685596763813268528391925500053853122284076159637499609875177820564194263 : Int) * 120412022089 * 9290480907872488133322930084640365188006032863092988323890920863897652628746272375846159841296279908111498331242615100435487989399521 := rfl
  have hBridge32 : ((-q11EdgeS000G011082F02LogY) * q11EdgeS000G011082F02LogP6) = N3.frac (10110508910110739861635587004671731439828530470428705491254139685596763813268528391925500053853122284076159637499609875177820564194263) (1118685592296174815105071034321918292639209066976012822917372649490195110967845065696798308875992390689048627336472408291762933299069320498019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (120412022089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17026931383 : Int) * (-17026931383 : Int) * (14499055063561823923921 : Int) = (289916392321390292689 : Int) * 120412022089 * 120412022089 := rfl
  have hBridge37 : (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) = N3.frac (289916392321390292689) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G011082F02LogY ^ 2) = (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogY) := pow_two q11EdgeS000G011082F02LogY
  have hBridge39 : (q11EdgeS000G011082F02LogY ^ 2) = N3.frac (289916392321390292689) (14499055063561823923921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 14499055063561823923921 - (289916392321390292689 : Int) * 1) * (14499055063561823923921 : Int) = (14209138671240433631232 : Int) * 1 * 14499055063561823923921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G011082F02LogY ^ 2)) = N3.frac (14209138671240433631232) (14499055063561823923921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1118685592296174815105071034321918292639209066976012822917372649490195110967845065696798308875992390689048627336472408291762933299069320498019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14499055063561823923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1096316873118364392429390223577531549505900159547201754630822272617072678446569560598529288956296332212763617237120879906623055649914596725096448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14209138671240433631232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10110508910110739861635587004671731439828530470428705491254139685596763813268528391925500053853122284076159637499609875177820564194263 : Int) * 14499055063561823923921 * (1096316873118364392429390223577531549505900159547201754630822272617072678446569560598529288956296332212763617237120879906623055649914596725096448 : Int) = (10110508910110739861635587004671731439828530470428705491254139685596763813268528391925500053853122284076159637499609875177820564194263 : Int) * 1118685592296174815105071034321918292639209066976012822917372649490195110967845065696798308875992390689048627336472408291762933299069320498019369 * (14209138671240433631232 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G011082F02LogY) * q11EdgeS000G011082F02LogP6) / ((1 : Rat) - (q11EdgeS000G011082F02LogY ^ 2))) = N3.frac (10110508910110739861635587004671731439828530470428705491254139685596763813268528391925500053853122284076159637499609875177820564194263) (1096316873118364392429390223577531549505900159547201754630822272617072678446569560598529288956296332212763617237120879906623055649914596725096448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1096316873118364392429390223577531549505900159547201754630822272617072678446569560598529288956296332212763617237120879906623055649914596725096448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (548158436559182196214695111788765774752950079773600877315411136308536339223284780299264644478148166106381808618560439953311527824957298362548224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10110508910110739861635587004671731439828530470428705491254139685596763813268528391925500053853122284076159637499609875177820564194263 : Int) * (548158436559182196214695111788765774752950079773600877315411136308536339223284780299264644478148166106381808618560439953311527824957298362548224 : Int) = (10110508910110739861635587004671731439828530470428705491254139685596763813268528391925500053853122284076159637499609875177820564194263 : Int) * 1 * 1096316873118364392429390223577531549505900159547201754630822272617072678446569560598529288956296332212763617237120879906623055649914596725096448 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G011082F02LogY) * q11EdgeS000G011082F02LogP6) / ((1 : Rat) - (q11EdgeS000G011082F02LogY ^ 2)))) = N3.frac (10110508910110739861635587004671731439828530470428705491254139685596763813268528391925500053853122284076159637499609875177820564194263) (548158436559182196214695111788765774752950079773600877315411136308536339223284780299264644478148166106381808618560439953311527824957298362548224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G011082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G011082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G011082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G011082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((827080725649 : Int) * 68719476736 - (51692545353 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G011082F02LogUp - q11EdgeS000G011082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827080725648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (51692545353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (827080725648 : Int) = (1 : Int) * 1099511627776 * (51692545353 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G011082F02LogUp - q11EdgeS000G011082F02LogDown) / q11EdgeS000G011082F02LogDown) = N3.frac (1) (827080725648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3472009136639638464327125330423421334562316211774421757714257986954370780806614620434565010789838824438325348700703020212005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (548158436559182196214695111788765774752950079773600877315411136308536339223284780299264644478148166106381808618560439953311527824957298362548224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-988547256011763031652184978607008770226310355538444055611727794750650835447914977501591869323231706755288850673876433591944 : Int) * 548158436559182196214695111788765774752950079773600877315411136308536339223284780299264644478148166106381808618560439953311527824957298362548224 - (10110508910110739861635587004671731439828530470428705491254139685596763813268528391925500053853122284076159637499609875177820564194263 : Int) * 3472009136639638464327125330423421334562316211774421757714257986954370780806614620434565010789838824438325348700703020212005) * (8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360 : Int) = (-2341067507442550855375760486087298440985453846637469120884795421765984803477096270782368042162852094033086528840777915365063955727101441939913113 : Int) * 3472009136639638464327125330423421334562316211774421757714257986954370780806614620434565010789838824438325348700703020212005 * 548158436559182196214695111788765774752950079773600877315411136308536339223284780299264644478148166106381808618560439953311527824957298362548224 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082F02LogY) * q11EdgeS000G011082F02LogP6) / ((1 : Rat) - (q11EdgeS000G011082F02LogY ^ 2))))) = N3.frac (-2341067507442550855375760486087298440985453846637469120884795421765984803477096270782368042162852094033086528840777915365063955727101441939913113) (8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G011082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (156829386680369051803978475128774387765774749691086066431639996426163579718575891580371278136677217323221724114959842668527086589324178227200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2341067507442550855375760486087298440985453846637469120884795421765984803477096270782368042162852094033086528840777915365063955727101441939913113 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360) * (156829386680369051803978475128774387765774749691086066431639996426163579718575891580371278136677217323221724114959842668527086589324178227200000000000000000000 : Int) = (498876916935793079914211308250787974028960727609530340333876186283996087698888152841130171185500458118802288477402066765198136294992453913152881173187884424587 : Int) * 8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082F02LogY) * q11EdgeS000G011082F02LogP6) / ((1 : Rat) - (q11EdgeS000G011082F02LogY ^ 2))))) + ((q11EdgeS000G011082F02LogK : Rat) * L2.lo)) = N3.frac (498876916935793079914211308250787974028960727609530340333876186283996087698888152841130171185500458118802288477402066765198136294992453913152881173187884424587) (156829386680369051803978475128774387765774749691086066431639996426163579718575891580371278136677217323221724114959842668527086589324178227200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3472009136639638464327125330423421334562316211774421757714257986954370780806614620434565010789838824438325348700703020212005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (548158436559182196214695111788765774752950079773600877315411136308536339223284780299264644478148166106381808618560439953311527824957298362548224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-988547256011763031652184978607008770226310355538444055611727794750650835447914977501591869323231706755288850673876433591944 : Int) * 548158436559182196214695111788765774752950079773600877315411136308536339223284780299264644478148166106381808618560439953311527824957298362548224 + (10110508910110739861635587004671731439828530470428705491254139685596763813268528391925500053853122284076159637499609875177820564194263 : Int) * 3472009136639638464327125330423421334562316211774421757714257986954370780806614620434565010789838824438325348700703020212005) * (8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360 : Int) = (-2341067507139235588072438290238230830845301903442613206771934257028360612909193356384312190405087092417492860318493126240075659471766825014085223 : Int) * 3472009136639638464327125330423421334562316211774421757714257986954370780806614620434565010789838824438325348700703020212005 * 548158436559182196214695111788765774752950079773600877315411136308536339223284780299264644478148166106381808618560439953311527824957298362548224 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082F02LogY) * q11EdgeS000G011082F02LogP6) / ((1 : Rat) - (q11EdgeS000G011082F02LogY ^ 2))))) = N3.frac (-2341067507139235588072438290238230830845301903442613206771934257028360612909193356384312190405087092417492860318493126240075659471766825014085223) (8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827080725648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2341067507139235588072438290238230830845301903442613206771934257028360612909193356384312190405087092417492860318493126240075659471766825014085223 : Int) * 827080725648 + (1 : Int) * 8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360) * (8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360 : Int) = (-2341067507129294144276917995210531720218727377799697325036213089309231563731276144952430594208259152397940697065110664278957449095754166039692903 : Int) * 8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360 * 827080725648 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082F02LogY) * q11EdgeS000G011082F02LogP6) / ((1 : Rat) - (q11EdgeS000G011082F02LogY ^ 2))))) + ((q11EdgeS000G011082F02LogUp - q11EdgeS000G011082F02LogDown) / q11EdgeS000G011082F02LogDown)) = N3.frac (-2341067507129294144276917995210531720218727377799697325036213089309231563731276144952430594208259152397940697065110664278957449095754166039692903) (8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G011082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (156829386680369051803978475128774387765774749691086066431639996426163579718575891580371278136677217323221724114959842668527086589324178227200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2341067507129294144276917995210531720218727377799697325036213089309231563731276144952430594208259152397940697065110664278957449095754166039692903 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360) * (156829386680369051803978475128774387765774749691086066431639996426163579718575891580371278136677217323221724114959842668527086589324178227200000000000000000000 : Int) = (498876916941767977511332630379440649380729766805963011479411723783228824392165053343393768166479219794781724972449223357454398926937860042927329083246321721973 : Int) * 8222376548387732943220426676831486621294251196604013159731167044628045088349271704488969667172222491595727129278406599299672917374359475438223360 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082F02LogY) * q11EdgeS000G011082F02LogP6) / ((1 : Rat) - (q11EdgeS000G011082F02LogY ^ 2))))) + ((q11EdgeS000G011082F02LogUp - q11EdgeS000G011082F02LogDown) / q11EdgeS000G011082F02LogDown)) + ((q11EdgeS000G011082F02LogK : Rat) * L2.hi)) = N3.frac (498876916941767977511332630379440649380729766805963011479411723783228824392165053343393768166479219794781724972449223357454398926937860042927329083246321721973) (156829386680369051803978475128774387765774749691086066431639996426163579718575891580371278136677217323221724114959842668527086589324178227200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (156829386680369051803978475128774387765774749691086066431639996426163579718575891580371278136677217323221724114959842668527086589324178227200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497564981988 : Int) * 156829386680369051803978475128774387765774749691086066431639996426163579718575891580371278136677217323221724114959842668527086589324178227200000000000000000000 ≤ (498876916935793079914211308250787974028960727609530340333876186283996087698888152841130171185500458118802288477402066765198136294992453913152881173187884424587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32121588016311699538887032710132613363403328222757363184337933477672731400603373215150546134067917032447656339380163588922945377715543402515370759409486528512 rfl
  have hInt115 : (498876916935793079914211308250787974028960727609530340333876186283996087698888152841130171185500458118802288477402066765198136294992453913152881173187884424587 : Int) * 1099511627776 < ((3497564981988 : Int)+1) * 156829386680369051803978475128774387765774749691086066431639996426163579718575891580371278136677217323221724114959842668527086589324178227200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124707798664057352265091442418641774402371421468328703247302062948490848317972518365220732002609300290774067775579679079604141211608634824684629240590513471487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082F02LogY) * q11EdgeS000G011082F02LogP6) / ((1 : Rat) - (q11EdgeS000G011082F02LogY ^ 2))))) + ((q11EdgeS000G011082F02LogK : Rat) * L2.lo))) = N3.frac (3497564981988) 1099511627776 := root129_rdn_cert (3497564981988 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (156829386680369051803978475128774387765774749691086066431639996426163579718575891580371278136677217323221724114959842668527086589324178227200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497564982031 : Int)-1) * 156829386680369051803978475128774387765774749691086066431639996426163579718575891580371278136677217323221724114959842668527086589324178227200000000000000000000 < (498876916941767977511332630379440649380729766805963011479411723783228824392165053343393768166479219794781724972449223357454398926937860042927329083246321721973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14756730246587469203943443062458015270097104812628004091932756270890889964255416024354424434540889229654550143119214491240779939811579180189006891120536322047 rfl
  have hInt119 : (498876916941767977511332630379440649380729766805963011479411723783228824392165053343393768166479219794781724972449223357454398926937860042927329083246321721973 : Int) * 1099511627776 ≤ (3497564982031 : Int) * 156829386680369051803978475128774387765774749691086066431639996426163579718575891580371278136677217323221724114959842668527086589324178227200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142072656433781582600035032066316372495677644878458062339707240155272689754320475556016853702136328093567173971840628177286306649512599047010993108879463677952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082F02LogY) * q11EdgeS000G011082F02LogP6) / ((1 : Rat) - (q11EdgeS000G011082F02LogY ^ 2))))) + ((q11EdgeS000G011082F02LogUp - q11EdgeS000G011082F02LogDown) / q11EdgeS000G011082F02LogDown)) + ((q11EdgeS000G011082F02LogK : Rat) * L2.hi))) = N3.frac (3497564982031) 1099511627776 := root129_rup_cert (3497564982031 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G011082F02LogPositive.lo = N3.frac (874391245497) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G011082F02LogPositive.hi = N3.frac (3497564982031) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497564981988 : Int) * 274877906944 = (874391245497 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082F02LogY) * q11EdgeS000G011082F02LogP6) / ((1 : Rat) - (q11EdgeS000G011082F02LogY ^ 2))))) + ((q11EdgeS000G011082F02LogK : Rat) * L2.lo))) = q11EdgeS000G011082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497564982031 : Int) * 1099511627776 = (3497564982031 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G011082F02LogY * q11EdgeS000G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082F02LogY) * q11EdgeS000G011082F02LogP6) / ((1 : Rat) - (q11EdgeS000G011082F02LogY ^ 2))))) + ((q11EdgeS000G011082F02LogUp - q11EdgeS000G011082F02LogDown) / q11EdgeS000G011082F02LogDown)) + ((q11EdgeS000G011082F02LogK : Rat) * L2.hi))) = q11EdgeS000G011082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G011082F02LogValue : QI := ⟨((874391245497 : Rat) / 274877906944), ((3497564982031 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082F02LogValue_exact : logI q11EdgeS000G011082F02LogArgument = q11EdgeS000G011082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G011082F02LogArgument q11EdgeS000G011082F02LogK q11EdgeS000G011082F02LogPositive q11EdgeS000G011082F02LogValue q11EdgeS000G011082F02LogK_exact q11EdgeS000G011082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F02LogArgument = N3.frac (37617129686549897806267870306781252623260361) (1562743144776808804440516743304534025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562743144776808804440516743304534025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562743144776808804440516743304534024999999 rfl
  have hInt7 : (0 : Int) * 1562743144776808804440516743304534025000000 < (37617129686549897806267870306781252623260361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37617129686549897806267870306781252623260360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G011082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082F02LogPositive.lo = N3.frac (874391245497) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G011082F02LogPositive.hi = N3.frac (3497564982031) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G011082F02LogValue.lo = N3.frac (874391245497) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G011082F02LogValue.hi = N3.frac (3497564982031) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (874391245497 : Int) * 274877906944 = (874391245497 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G011082F02LogPositive.lo = q11EdgeS000G011082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497564982031 : Int) * 1099511627776 = (3497564982031 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G011082F02LogPositive.hi = q11EdgeS000G011082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G011082F02AtanMagnitude : Rat := ((6133228527748511426269 : Rat) / 25249019025000000000)
def q11EdgeS000G011082F02AtanReduced : Rat := ((25249019025000000000 : Rat) / 6133228527748511426269)
def q11EdgeS000G011082F02AtanRatio : Rat := ((25249019025000000000 : Rat) / 6133228527748511426269)
def q11EdgeS000G011082F02AtanDown : Rat := ((4526423543 : Rat) / 1099511627776)
def q11EdgeS000G011082F02AtanUp : Rat := ((565802943 : Rat) / 137438953472)
def q11EdgeS000G011082F02AtanIndex : Nat := 0
theorem q11EdgeS000G011082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G011082F02AtanArgument = q11EdgeS000G011082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G011082F02AtanArgument = N3.frac (6133228527748511426269) (25249019025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt5 : (0 : Int) * 25249019025000000000 ≤ (6133228527748511426269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133228527748511426269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G011082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G011082F02AtanMagnitude = N3.frac (6133228527748511426269) (25249019025000000000) := rfl
  have hInt8 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6133228527748511426269 : Int) * 25249019025000000000 = (6133228527748511426269 : Int) * 25249019025000000000 := rfl
  have hBridge11 : q11EdgeS000G011082F02AtanArgument = q11EdgeS000G011082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G011082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G011082F02AtanMagnitude = q11EdgeS000G011082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G011082F02AtanMagnitude = N3.frac (6133228527748511426269) (25249019025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt5 : (1 : Int) * 25249019025000000000 < (6133228527748511426269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6107979508723511426268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G011082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6133228527748511426269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6133228527748511426269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25249019025000000000 * (6133228527748511426269 : Int) = (25249019025000000000 : Int) * 1 * (6133228527748511426269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G011082F02AtanMagnitude) = N3.frac (25249019025000000000) (6133228527748511426269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G011082F02AtanReduced = N3.frac (25249019025000000000) (6133228527748511426269) := rfl
  have hInt14 : (6133228527748511426269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6133228527748511426269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25249019025000000000 : Int) * 6133228527748511426269 = (25249019025000000000 : Int) * 6133228527748511426269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G011082F02AtanMagnitude) = q11EdgeS000G011082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G011082F02AtanIndex_exact : atIdx q11EdgeS000G011082F02AtanReduced = q11EdgeS000G011082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G011082F02AtanReduced = N3.frac (25249019025000000000) (6133228527748511426269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6133228527748511426269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6133228527748511426268 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25249019025000000000 : Int) * 8 < (1 : Int) * 6133228527748511426269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5931236375548511426268 rfl
  have hBridge13 : q11EdgeS000G011082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G011082F02AtanIndex]
theorem q11EdgeS000G011082F02AtanRatio_exact : (q11EdgeS000G011082F02AtanReduced - (q11EdgeS000G011082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G011082F02AtanReduced * ((q11EdgeS000G011082F02AtanIndex : Rat) / 4)) = q11EdgeS000G011082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G011082F02AtanReduced = N3.frac (25249019025000000000) (6133228527748511426269) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G011082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G011082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G011082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G011082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6133228527748511426269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6133228527748511426269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25249019025000000000 : Int) * 1 - (0 : Int) * 6133228527748511426269) * (6133228527748511426269 : Int) = (25249019025000000000 : Int) * 6133228527748511426269 * 1 := rfl
  have hBridge16 : (q11EdgeS000G011082F02AtanReduced - ((q11EdgeS000G011082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (25249019025000000000) (6133228527748511426269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6133228527748511426269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25249019025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6133228527748511426269 * 1 := rfl
  have hBridge22 : (q11EdgeS000G011082F02AtanReduced * ((q11EdgeS000G011082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G011082F02AtanReduced * ((q11EdgeS000G011082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6133228527748511426269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6133228527748511426269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25249019025000000000 : Int) * 1 * (6133228527748511426269 : Int) = (25249019025000000000 : Int) * 6133228527748511426269 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082F02AtanReduced - ((q11EdgeS000G011082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082F02AtanReduced * ((q11EdgeS000G011082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25249019025000000000) (6133228527748511426269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G011082F02AtanRatio = N3.frac (25249019025000000000) (6133228527748511426269) := rfl
  have hInt35 : (6133228527748511426269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6133228527748511426269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25249019025000000000 : Int) * 6133228527748511426269 = (25249019025000000000 : Int) * 6133228527748511426269 := rfl
  have hBridge38 : ((q11EdgeS000G011082F02AtanReduced - ((q11EdgeS000G011082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082F02AtanReduced * ((q11EdgeS000G011082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G011082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G011082F02AtanDown_exact : rdn q11EdgeS000G011082F02AtanRatio = q11EdgeS000G011082F02AtanDown := by
  have hBridge1 : q11EdgeS000G011082F02AtanRatio = N3.frac (25249019025000000000) (6133228527748511426269) := rfl
  have hInt2 : 0 < (6133228527748511426269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4526423543 : Int) * 6133228527748511426269 ≤ (25249019025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5324851535331489748933 rfl
  have hInt4 : (25249019025000000000 : Int) * 1099511627776 < ((4526423543 : Int)+1) * 6133228527748511426269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 808376992417021677335 rfl
  have hBridge5 : (rdn q11EdgeS000G011082F02AtanRatio) = N3.frac (4526423543) 1099511627776 := root129_rdn_cert (4526423543 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082F02AtanDown = N3.frac (4526423543) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4526423543 : Int) * 1099511627776 = (4526423543 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G011082F02AtanRatio) = q11EdgeS000G011082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G011082F02AtanUp_exact : rup q11EdgeS000G011082F02AtanRatio = q11EdgeS000G011082F02AtanUp := by
  have hBridge1 : q11EdgeS000G011082F02AtanRatio = N3.frac (25249019025000000000) (6133228527748511426269) := rfl
  have hInt2 : 0 < (6133228527748511426269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4526423544 : Int)-1) * 6133228527748511426269 < (25249019025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5324851535331489748932 rfl
  have hInt4 : (25249019025000000000 : Int) * 1099511627776 ≤ (4526423544 : Int) * 6133228527748511426269 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 808376992417021677336 rfl
  have hBridge5 : (rup q11EdgeS000G011082F02AtanRatio) = N3.frac (4526423544) 1099511627776 := root129_rup_cert (4526423544 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082F02AtanUp = N3.frac (565802943) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4526423544 : Int) * 137438953472 = (565802943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G011082F02AtanRatio) = q11EdgeS000G011082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G011082F02AtanH0 : Rat := ((8947445281598430565947569421422486915492834745022368881336366857927018073738113413610737716714324485470721820852789299779733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G011082F02AtanH1 : Rat := ((2467039940148040180041246825878700143373542704666855669604479082887423249889303549434189783501704443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G011082F02AtanH2 : Rat := ((1224410193811231356312451271707046781699280753888108297492704351305911876213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G011082F02AtanH3 : Rat := ((144686754902363711473850625058767734641139935905439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G011082F02AtanH4 : Rat := ((13297999619170105299712295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G011082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082F02AtanP1 : Rat := ((20488510090624672849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G011082F02AtanP2 : Rat := ((419779045733629040039761308988277776801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G011082F02AtanP3 : Rat := ((8600647214346254611620590927948709691875733208527666776049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G011082F02AtanP4 : Rat := ((176214447237036221162527097019760024566502025078165101202572595534727173793601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G011082F02AtanP5 : Rat := ((3610371480329865619774427551777552086444457520661685524644626599031330995049380368025456874639249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G011082F02AtanP6 : Rat := ((73971132505641989317658467035060015754730798612738480907779587200357627928357051891476987883085248896929945520050401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G011082F02AtanH6_exact : hsum (-q11EdgeS000G011082F02AtanDown ^ 2) 6 0 = q11EdgeS000G011082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G011082F02AtanDown = N3.frac (4526423543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4526423543 : Int) * (4526423543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20488510090624672849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F02AtanDown ^ 2) = (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) := pow_two q11EdgeS000G011082F02AtanDown
  have hBridge8 : (q11EdgeS000G011082F02AtanDown ^ 2) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F02AtanDown ^ 2)) = N3.frac (-20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G011082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G011082F02AtanH5_exact : hsum (-q11EdgeS000G011082F02AtanDown ^ 2) 5 1 = q11EdgeS000G011082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G011082F02AtanDown = N3.frac (4526423543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4526423543 : Int) * (4526423543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20488510090624672849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F02AtanDown ^ 2) = (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) := pow_two q11EdgeS000G011082F02AtanDown
  have hBridge8 : (q11EdgeS000G011082F02AtanDown ^ 2) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F02AtanDown ^ 2)) = N3.frac (-20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-20488510090624672849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH6)) = q11EdgeS000G011082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F02AtanDown ^ 2) 5 0 q11EdgeS000G011082F02AtanH6 q11EdgeS000G011082F02AtanH5 q11EdgeS000G011082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9b2cd9e22c698d35 : q11EdgeS000G011082F02AtanH4 = N3.frac (13297999619170105299712295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F02AtanH4_exact : hsum (-q11EdgeS000G011082F02AtanDown ^ 2) 4 2 = q11EdgeS000G011082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G011082F02AtanDown = N3.frac (4526423543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4526423543 : Int) * (4526423543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20488510090624672849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F02AtanDown ^ 2) = (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) := pow_two q11EdgeS000G011082F02AtanDown
  have hBridge8 : (q11EdgeS000G011082F02AtanDown ^ 2) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F02AtanDown ^ 2)) = N3.frac (-20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F02AtanH4 = N3.frac (13297999619170105299712295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b2cd9e22c698d35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-20488510090624672849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-20488510090624672849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH5) = N3.frac (-20488510090624672849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-20488510090624672849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297999619170105299712295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH5)) = N3.frac (13297999619170105299712295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297999619170105299712295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297999619170105299712295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH5)) = q11EdgeS000G011082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F02AtanDown ^ 2) 4 1 q11EdgeS000G011082F02AtanH5 q11EdgeS000G011082F02AtanH4 q11EdgeS000G011082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9ed9caae5ec934f5 : q11EdgeS000G011082F02AtanH3 = N3.frac (144686754902363711473850625058767734641139935905439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F02AtanH3_exact : hsum (-q11EdgeS000G011082F02AtanDown ^ 2) 3 3 = q11EdgeS000G011082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G011082F02AtanDown = N3.frac (4526423543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4526423543 : Int) * (4526423543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20488510090624672849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F02AtanDown ^ 2) = (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) := pow_two q11EdgeS000G011082F02AtanDown
  have hBridge8 : (q11EdgeS000G011082F02AtanDown ^ 2) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F02AtanDown ^ 2)) = N3.frac (-20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F02AtanH3 = N3.frac (144686754902363711473850625058767734641139935905439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ed9caae5ec934f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F02AtanH4 = N3.frac (13297999619170105299712295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b2cd9e22c698d35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-20488510090624672849 : Int) * (13297999619170105299712295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-272456199382489759167625734897757828197978455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH4) = N3.frac (-272456199382489759167625734897757828197978455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-272456199382489759167625734897757828197978455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686754902363711473850625058767734641139935905439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH4)) = N3.frac (144686754902363711473850625058767734641139935905439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686754902363711473850625058767734641139935905439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686754902363711473850625058767734641139935905439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH4)) = q11EdgeS000G011082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F02AtanDown ^ 2) 3 2 q11EdgeS000G011082F02AtanH4 q11EdgeS000G011082F02AtanH3 q11EdgeS000G011082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2fc5262b77c67eed : q11EdgeS000G011082F02AtanH2 = N3.frac (1224410193811231356312451271707046781699280753888108297492704351305911876213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F02AtanH2_exact : hsum (-q11EdgeS000G011082F02AtanDown ^ 2) 2 4 = q11EdgeS000G011082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G011082F02AtanDown = N3.frac (4526423543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4526423543 : Int) * (4526423543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20488510090624672849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F02AtanDown ^ 2) = (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) := pow_two q11EdgeS000G011082F02AtanDown
  have hBridge8 : (q11EdgeS000G011082F02AtanDown ^ 2) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F02AtanDown ^ 2)) = N3.frac (-20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F02AtanH2 = N3.frac (1224410193811231356312451271707046781699280753888108297492704351305911876213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fc5262b77c67eed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F02AtanH3 = N3.frac (144686754902363711473850625058767734641139935905439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ed9caae5ec934f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-20488510090624672849 : Int) * (144686754902363711473850625058767734641139935905439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2964416037796817754779261559149953833117329339128097113749237974725711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH3) = N3.frac (-2964416037796817754779261559149953833117329339128097113749237974725711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2964416037796817754779261559149953833117329339128097113749237974725711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224410193811231356312451271707046781699280753888108297492704351305911876213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH3)) = N3.frac (1224410193811231356312451271707046781699280753888108297492704351305911876213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224410193811231356312451271707046781699280753888108297492704351305911876213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224410193811231356312451271707046781699280753888108297492704351305911876213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH3)) = q11EdgeS000G011082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F02AtanDown ^ 2) 2 3 q11EdgeS000G011082F02AtanH3 q11EdgeS000G011082F02AtanH2 q11EdgeS000G011082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e08d7e8fd3ecc009 : q11EdgeS000G011082F02AtanH1 = N3.frac (2467039940148040180041246825878700143373542704666855669604479082887423249889303549434189783501704443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F02AtanH1_exact : hsum (-q11EdgeS000G011082F02AtanDown ^ 2) 1 5 = q11EdgeS000G011082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G011082F02AtanDown = N3.frac (4526423543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4526423543 : Int) * (4526423543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20488510090624672849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F02AtanDown ^ 2) = (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) := pow_two q11EdgeS000G011082F02AtanDown
  have hBridge8 : (q11EdgeS000G011082F02AtanDown ^ 2) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F02AtanDown ^ 2)) = N3.frac (-20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F02AtanH1 = N3.frac (2467039940148040180041246825878700143373542704666855669604479082887423249889303549434189783501704443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e08d7e8fd3ecc009
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F02AtanH2 = N3.frac (1224410193811231356312451271707046781699280753888108297492704351305911876213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fc5262b77c67eed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-20488510090624672849 : Int) * (1224410193811231356312451271707046781699280753888108297492704351305911876213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-25086340610965125003244747132548992581018655078279684353974147240533387336285842331426910040837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH2) = N3.frac (-25086340610965125003244747132548992581018655078279684353974147240533387336285842331426910040837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-25086340610965125003244747132548992581018655078279684353974147240533387336285842331426910040837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467039940148040180041246825878700143373542704666855669604479082887423249889303549434189783501704443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH2)) = N3.frac (2467039940148040180041246825878700143373542704666855669604479082887423249889303549434189783501704443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467039940148040180041246825878700143373542704666855669604479082887423249889303549434189783501704443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467039940148040180041246825878700143373542704666855669604479082887423249889303549434189783501704443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH2)) = q11EdgeS000G011082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F02AtanDown ^ 2) 1 4 q11EdgeS000G011082F02AtanH2 q11EdgeS000G011082F02AtanH1 q11EdgeS000G011082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a845747dc670ef45 : q11EdgeS000G011082F02AtanH0 = N3.frac (8947445281598430565947569421422486915492834745022368881336366857927018073738113413610737716714324485470721820852789299779733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F02AtanH0_exact : hsum (-q11EdgeS000G011082F02AtanDown ^ 2) 0 6 = q11EdgeS000G011082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G011082F02AtanDown = N3.frac (4526423543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4526423543 : Int) * (4526423543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20488510090624672849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F02AtanDown ^ 2) = (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) := pow_two q11EdgeS000G011082F02AtanDown
  have hBridge8 : (q11EdgeS000G011082F02AtanDown ^ 2) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F02AtanDown ^ 2)) = N3.frac (-20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F02AtanH0 = N3.frac (8947445281598430565947569421422486915492834745022368881336366857927018073738113413610737716714324485470721820852789299779733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a845747dc670ef45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F02AtanH1 = N3.frac (2467039940148040180041246825878700143373542704666855669604479082887423249889303549434189783501704443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e08d7e8fd3ecc009
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-20488510090624672849 : Int) * (2467039940148040180041246825878700143373542704666855669604479082887423249889303549434189783501704443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-50545972707697210190509567949229059595827130890590621867812486325936550241325780983432401353100454682670032780764768107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH1) = N3.frac (-50545972707697210190509567949229059595827130890590621867812486325936550241325780983432401353100454682670032780764768107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-50545972707697210190509567949229059595827130890590621867812486325936550241325780983432401353100454682670032780764768107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947445281598430565947569421422486915492834745022368881336366857927018073738113413610737716714324485470721820852789299779733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH1)) = N3.frac (8947445281598430565947569421422486915492834745022368881336366857927018073738113413610737716714324485470721820852789299779733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947445281598430565947569421422486915492834745022368881336366857927018073738113413610737716714324485470721820852789299779733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947445281598430565947569421422486915492834745022368881336366857927018073738113413610737716714324485470721820852789299779733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082F02AtanDown ^ 2)) * q11EdgeS000G011082F02AtanH1)) = q11EdgeS000G011082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F02AtanDown ^ 2) 0 5 q11EdgeS000G011082F02AtanH1 q11EdgeS000G011082F02AtanH0 q11EdgeS000G011082F02AtanH1_exact hBridge33
theorem q11EdgeS000G011082F02AtanP0_exact : (q11EdgeS000G011082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G011082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G011082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7c01a195692d6812 : q11EdgeS000G011082F02AtanP1 = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F02AtanP1_exact : (q11EdgeS000G011082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G011082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G011082F02AtanP1 = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c01a195692d6812
  have hBridge2 : q11EdgeS000G011082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082F02AtanDown = N3.frac (4526423543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4526423543 : Int) * (4526423543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20488510090624672849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F02AtanDown ^ 2) = (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) := pow_two q11EdgeS000G011082F02AtanDown
  have hBridge10 : (q11EdgeS000G011082F02AtanDown ^ 2) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (20488510090624672849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20488510090624672849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F02AtanP0 * (q11EdgeS000G011082F02AtanDown ^ 2)) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20488510090624672849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (20488510090624672849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F02AtanP0 * (q11EdgeS000G011082F02AtanDown ^ 2)) = q11EdgeS000G011082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F02AtanDown ^ 2) 0 q11EdgeS000G011082F02AtanP0 q11EdgeS000G011082F02AtanP1 q11EdgeS000G011082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f9521409b796b108 : q11EdgeS000G011082F02AtanP2 = N3.frac (419779045733629040039761308988277776801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F02AtanP2_exact : (q11EdgeS000G011082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G011082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G011082F02AtanP2 = N3.frac (419779045733629040039761308988277776801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f9521409b796b108
  have hBridge2 : q11EdgeS000G011082F02AtanP1 = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c01a195692d6812
  have hBridge3 : q11EdgeS000G011082F02AtanDown = N3.frac (4526423543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4526423543 : Int) * (4526423543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20488510090624672849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F02AtanDown ^ 2) = (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) := pow_two q11EdgeS000G011082F02AtanDown
  have hBridge10 : (q11EdgeS000G011082F02AtanDown ^ 2) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20488510090624672849 : Int) * (20488510090624672849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (419779045733629040039761308988277776801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F02AtanP1 * (q11EdgeS000G011082F02AtanDown ^ 2)) = N3.frac (419779045733629040039761308988277776801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (419779045733629040039761308988277776801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (419779045733629040039761308988277776801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F02AtanP1 * (q11EdgeS000G011082F02AtanDown ^ 2)) = q11EdgeS000G011082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F02AtanDown ^ 2) 1 q11EdgeS000G011082F02AtanP1 q11EdgeS000G011082F02AtanP2 q11EdgeS000G011082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_718859eaad34a811 : q11EdgeS000G011082F02AtanP3 = N3.frac (8600647214346254611620590927948709691875733208527666776049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F02AtanP3_exact : (q11EdgeS000G011082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G011082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G011082F02AtanP3 = N3.frac (8600647214346254611620590927948709691875733208527666776049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_718859eaad34a811
  have hBridge2 : q11EdgeS000G011082F02AtanP2 = N3.frac (419779045733629040039761308988277776801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f9521409b796b108
  have hBridge3 : q11EdgeS000G011082F02AtanDown = N3.frac (4526423543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4526423543 : Int) * (4526423543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20488510090624672849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F02AtanDown ^ 2) = (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) := pow_two q11EdgeS000G011082F02AtanDown
  have hBridge10 : (q11EdgeS000G011082F02AtanDown ^ 2) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (419779045733629040039761308988277776801 : Int) * (20488510090624672849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8600647214346254611620590927948709691875733208527666776049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F02AtanP2 * (q11EdgeS000G011082F02AtanDown ^ 2)) = N3.frac (8600647214346254611620590927948709691875733208527666776049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8600647214346254611620590927948709691875733208527666776049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8600647214346254611620590927948709691875733208527666776049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F02AtanP2 * (q11EdgeS000G011082F02AtanDown ^ 2)) = q11EdgeS000G011082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F02AtanDown ^ 2) 2 q11EdgeS000G011082F02AtanP2 q11EdgeS000G011082F02AtanP3 q11EdgeS000G011082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_afb6b6c61d5f9400 : q11EdgeS000G011082F02AtanP4 = N3.frac (176214447237036221162527097019760024566502025078165101202572595534727173793601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F02AtanP4_exact : (q11EdgeS000G011082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G011082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G011082F02AtanP4 = N3.frac (176214447237036221162527097019760024566502025078165101202572595534727173793601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afb6b6c61d5f9400
  have hBridge2 : q11EdgeS000G011082F02AtanP3 = N3.frac (8600647214346254611620590927948709691875733208527666776049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_718859eaad34a811
  have hBridge3 : q11EdgeS000G011082F02AtanDown = N3.frac (4526423543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4526423543 : Int) * (4526423543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20488510090624672849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F02AtanDown ^ 2) = (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) := pow_two q11EdgeS000G011082F02AtanDown
  have hBridge10 : (q11EdgeS000G011082F02AtanDown ^ 2) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8600647214346254611620590927948709691875733208527666776049 : Int) * (20488510090624672849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (176214447237036221162527097019760024566502025078165101202572595534727173793601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F02AtanP3 * (q11EdgeS000G011082F02AtanDown ^ 2)) = N3.frac (176214447237036221162527097019760024566502025078165101202572595534727173793601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176214447237036221162527097019760024566502025078165101202572595534727173793601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (176214447237036221162527097019760024566502025078165101202572595534727173793601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F02AtanP3 * (q11EdgeS000G011082F02AtanDown ^ 2)) = q11EdgeS000G011082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F02AtanDown ^ 2) 3 q11EdgeS000G011082F02AtanP3 q11EdgeS000G011082F02AtanP4 q11EdgeS000G011082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_43369dfdab23badb : q11EdgeS000G011082F02AtanP5 = N3.frac (3610371480329865619774427551777552086444457520661685524644626599031330995049380368025456874639249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F02AtanP5_exact : (q11EdgeS000G011082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G011082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G011082F02AtanP5 = N3.frac (3610371480329865619774427551777552086444457520661685524644626599031330995049380368025456874639249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43369dfdab23badb
  have hBridge2 : q11EdgeS000G011082F02AtanP4 = N3.frac (176214447237036221162527097019760024566502025078165101202572595534727173793601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afb6b6c61d5f9400
  have hBridge3 : q11EdgeS000G011082F02AtanDown = N3.frac (4526423543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4526423543 : Int) * (4526423543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20488510090624672849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F02AtanDown ^ 2) = (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) := pow_two q11EdgeS000G011082F02AtanDown
  have hBridge10 : (q11EdgeS000G011082F02AtanDown ^ 2) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176214447237036221162527097019760024566502025078165101202572595534727173793601 : Int) * (20488510090624672849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3610371480329865619774427551777552086444457520661685524644626599031330995049380368025456874639249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F02AtanP4 * (q11EdgeS000G011082F02AtanDown ^ 2)) = N3.frac (3610371480329865619774427551777552086444457520661685524644626599031330995049380368025456874639249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3610371480329865619774427551777552086444457520661685524644626599031330995049380368025456874639249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3610371480329865619774427551777552086444457520661685524644626599031330995049380368025456874639249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F02AtanP4 * (q11EdgeS000G011082F02AtanDown ^ 2)) = q11EdgeS000G011082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F02AtanDown ^ 2) 4 q11EdgeS000G011082F02AtanP4 q11EdgeS000G011082F02AtanP5 q11EdgeS000G011082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9eae197d1e9a8fde : q11EdgeS000G011082F02AtanP6 = N3.frac (73971132505641989317658467035060015754730798612738480907779587200357627928357051891476987883085248896929945520050401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F02AtanP6_exact : (q11EdgeS000G011082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G011082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G011082F02AtanP6 = N3.frac (73971132505641989317658467035060015754730798612738480907779587200357627928357051891476987883085248896929945520050401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9eae197d1e9a8fde
  have hBridge2 : q11EdgeS000G011082F02AtanP5 = N3.frac (3610371480329865619774427551777552086444457520661685524644626599031330995049380368025456874639249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43369dfdab23badb
  have hBridge3 : q11EdgeS000G011082F02AtanDown = N3.frac (4526423543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4526423543 : Int) * (4526423543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20488510090624672849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F02AtanDown ^ 2) = (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanDown) := pow_two q11EdgeS000G011082F02AtanDown
  have hBridge10 : (q11EdgeS000G011082F02AtanDown ^ 2) = N3.frac (20488510090624672849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3610371480329865619774427551777552086444457520661685524644626599031330995049380368025456874639249 : Int) * (20488510090624672849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (73971132505641989317658467035060015754730798612738480907779587200357627928357051891476987883085248896929945520050401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F02AtanP5 * (q11EdgeS000G011082F02AtanDown ^ 2)) = N3.frac (73971132505641989317658467035060015754730798612738480907779587200357627928357051891476987883085248896929945520050401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73971132505641989317658467035060015754730798612738480907779587200357627928357051891476987883085248896929945520050401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (73971132505641989317658467035060015754730798612738480907779587200357627928357051891476987883085248896929945520050401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F02AtanP5 * (q11EdgeS000G011082F02AtanDown ^ 2)) = q11EdgeS000G011082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F02AtanDown ^ 2) 5 q11EdgeS000G011082F02AtanP5 q11EdgeS000G011082F02AtanP6 q11EdgeS000G011082F02AtanP5_exact hBridge19
def q11EdgeS000G011082F02AtanSeries : QI := ⟨((636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977 : Rat) / (45045 * 2 ^ 520)), ((636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G011082F02AtanShifted : QI := ⟨((636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977 : Rat) / (45045 * 2 ^ 520)), ((636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G011082F02AtanPositive : QI := ⟨((4620134354136651275073289749960261473299295366895043093642860620469790932642408688118023867521804189503412669047338271799403792458931884831663376187249522392694500578509280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4620134354139333372779551306520136249543399114064743377595315873092502662549578056333326749120824618651932440101347415976447551446612974730668063092818914737708185666875468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G011082F02AtanValue : QI := ⟨((1722582428205 : Rat) / 1099511627776), ((1722582428207 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b89dc1f0ac85c01e : q11EdgeS000G011082F02AtanSeries.lo = N3.frac (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fbf28dc21dfa4e64 : q11EdgeS000G011082F02AtanSeries.hi = N3.frac (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F02AtanSeries_exact : atser q11EdgeS000G011082F02AtanRatio = q11EdgeS000G011082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G011082F02AtanRatio q11EdgeS000G011082F02AtanDown q11EdgeS000G011082F02AtanUp q11EdgeS000G011082F02AtanH0 q11EdgeS000G011082F02AtanP6 q11EdgeS000G011082F02AtanSeries
    q11EdgeS000G011082F02AtanDown_exact q11EdgeS000G011082F02AtanUp_exact q11EdgeS000G011082F02AtanH0_exact q11EdgeS000G011082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F02AtanDown = N3.frac (4526423543) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G011082F02AtanUp = N3.frac (565802943) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G011082F02AtanH0 = N3.frac (8947445281598430565947569421422486915492834745022368881336366857927018073738113413610737716714324485470721820852789299779733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a845747dc670ef45
  have hBridge7 : q11EdgeS000G011082F02AtanP6 = N3.frac (73971132505641989317658467035060015754730798612738480907779587200357627928357051891476987883085248896929945520050401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9eae197d1e9a8fde
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4526423543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4526423543 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G011082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4526423543 : Int) * (8947445281598430565947569421422486915492834745022368881336366857927018073738113413610737716714324485470721820852789299779733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (40499926972331400785555892332753633323896218637677652566111504247805790784754706571771739838533782956376036687111893823741468165454019 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanH0) = N3.frac (40499926972331400785555892332753633323896218637677652566111504247805790784754706571771739838533782956376036687111893823741468165454019) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4526423543 : Int) * (73971132505641989317658467035060015754730798612738480907779587200357627928357051891476987883085248896929945520050401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (334824675675910480776803790820785061730164400467891199683029535358520225074549676991654118996722802083078485823663513632990743 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanP6) = N3.frac (334824675675910480776803790820785061730164400467891199683029535358520225074549676991654118996722802083078485823663513632990743) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (334824675675910480776803790820785061730164400467891199683029535358520225074549676991654118996722802083078485823663513632990743 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (334824675675910480776803790820785061730164400467891199683029535358520225074549676991654118996722802083078485823663513632990743 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanP6) / (13 : Rat)) = N3.frac (334824675675910480776803790820785061730164400467891199683029535358520225074549676991654118996722802083078485823663513632990743) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((40499926972331400785555892332753633323896218637677652566111504247805790784754706571771739838533782956376036687111893823741468165454019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (334824675675910480776803790820785061730164400467891199683029535358520225074549676991654118996722802083078485823663513632990743 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanH0) - ((q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanP6) / (13 : Rat))) = N3.frac (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((40499926972331400785555892332753633323896218637677652566111504247805790784754706571771739838533782956376036687111893823741468165454019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (334824675675910480776803790820785061730164400467891199683029535358520225074549676991654118996722802083078485823663513632990743 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (636498296321658754421878006546739745202239314905557272318237885753636476095135703279829814268084115675919256185264874614059782899866959209206089804791836101967 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanH0) + ((q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanP6) / (13 : Rat))) = N3.frac (636498296321658754421878006546739745202239314905557272318237885753636476095135703279829814268084115675919256185264874614059782899866959209206089804791836101967) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((565802943 : Int) * 1099511627776 - (4526423543 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G011082F02AtanUp - q11EdgeS000G011082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((636498296321658754421878006546739745202239314905557272318237885753636476095135703279829814268084115675919256185264874614059782899866959209206089804791836101967 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanH0) + ((q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G011082F02AtanUp - q11EdgeS000G011082F02AtanDown)) = N3.frac (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G011082F02AtanSeries.lo = N3.frac (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b89dc1f0ac85c01e
  have hBridge52 : q11EdgeS000G011082F02AtanSeries.hi = N3.frac (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbf28dc21dfa4e64
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanH0) - ((q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanP6) / (13 : Rat))) = q11EdgeS000G011082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanH0) + ((q11EdgeS000G011082F02AtanDown * q11EdgeS000G011082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G011082F02AtanUp - q11EdgeS000G011082F02AtanDown)) = q11EdgeS000G011082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d18381c6b081ba18 : q11EdgeS000G011082F02AtanShifted.lo = N3.frac (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_392f5b414cade6b2 : q11EdgeS000G011082F02AtanShifted.hi = N3.frac (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F02AtanShifted_exact : atanS q11EdgeS000G011082F02AtanReduced = q11EdgeS000G011082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G011082F02AtanReduced q11EdgeS000G011082F02AtanRatio q11EdgeS000G011082F02AtanIndex q11EdgeS000G011082F02AtanSeries q11EdgeS000G011082F02AtanShifted
    q11EdgeS000G011082F02AtanIndex_exact q11EdgeS000G011082F02AtanRatio_exact q11EdgeS000G011082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F02AtanSeries.lo = N3.frac (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b89dc1f0ac85c01e
  have hBridge5 : q11EdgeS000G011082F02AtanSeries.hi = N3.frac (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbf28dc21dfa4e64
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G011082F02AtanSeries.lo) = N3.frac (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G011082F02AtanSeries.hi) = N3.frac (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G011082F02AtanShifted.lo = N3.frac (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d18381c6b081ba18
  have hBridge17 : q11EdgeS000G011082F02AtanShifted.hi = N3.frac (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_392f5b414cade6b2
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G011082F02AtanSeries.lo) = q11EdgeS000G011082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G011082F02AtanSeries.hi) = q11EdgeS000G011082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G011082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d4ea28b9e5cecd54 : q11EdgeS000G011082F02AtanPositive.lo = N3.frac (4620134354136651275073289749960261473299295366895043093642860620469790932642408688118023867521804189503412669047338271799403792458931884831663376187249522392694500578509280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86fa86e766a0b936 : q11EdgeS000G011082F02AtanPositive.hi = N3.frac (4620134354139333372779551306520136249543399114064743377595315873092502662549578056333326749120824618651932440101347415976447551446612974730668063092818914737708185666875468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F02AtanPositive_exact : atanP q11EdgeS000G011082F02AtanMagnitude = q11EdgeS000G011082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G011082F02AtanMagnitude q11EdgeS000G011082F02AtanReduced q11EdgeS000G011082F02AtanShifted q11EdgeS000G011082F02AtanPositive
    q11EdgeS000G011082F02AtanReduced_exact q11EdgeS000G011082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F02AtanMagnitude = N3.frac (6133228527748511426269) (25249019025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt7 : (1 : Int) * 25249019025000000000 < (6133228527748511426269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6107979508723511426268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G011082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G011082F02AtanShifted.lo = N3.frac (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d18381c6b081ba18
  have hBridge24 : q11EdgeS000G011082F02AtanShifted.hi = N3.frac (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_392f5b414cade6b2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (636498296462277917870861876609323792418272491148002875654581511244087201341460573254966156626403304088414252026159278726423544228192413273679630616413677079887 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4620134354136651275073289749960261473299295366895043093642860620469790932642408688118023867521804189503412669047338271799403792458931884831663376187249522392694500578509280557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082F02AtanShifted.hi) = N3.frac (4620134354136651275073289749960261473299295366895043093642860620469790932642408688118023867521804189503412669047338271799403792458931884831663376187249522392694500578509280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (636498296321658754421878006544419410199805255273774022047849845275846436799893217266026419588049570516152626923712711569412493881431225302448101655315210252977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4620134354139333372779551306520136249543399114064743377595315873092502662549578056333326749120824618651932440101347415976447551446612974730668063092818914737708185666875468499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082F02AtanShifted.lo) = N3.frac (4620134354139333372779551306520136249543399114064743377595315873092502662549578056333326749120824618651932440101347415976447551446612974730668063092818914737708185666875468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G011082F02AtanPositive.lo = N3.frac (4620134354136651275073289749960261473299295366895043093642860620469790932642408688118023867521804189503412669047338271799403792458931884831663376187249522392694500578509280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4ea28b9e5cecd54
  have hBridge46 : q11EdgeS000G011082F02AtanPositive.hi = N3.frac (4620134354139333372779551306520136249543399114064743377595315873092502662549578056333326749120824618651932440101347415976447551446612974730668063092818914737708185666875468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86fa86e766a0b936
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4620134354136651275073289749960261473299295366895043093642860620469790932642408688118023867521804189503412669047338271799403792458931884831663376187249522392694500578509280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4620134354136651275073289749960261473299295366895043093642860620469790932642408688118023867521804189503412669047338271799403792458931884831663376187249522392694500578509280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082F02AtanShifted.hi) = q11EdgeS000G011082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4620134354139333372779551306520136249543399114064743377595315873092502662549578056333326749120824618651932440101347415976447551446612974730668063092818914737708185666875468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4620134354139333372779551306520136249543399114064743377595315873092502662549578056333326749120824618651932440101347415976447551446612974730668063092818914737708185666875468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082F02AtanShifted.lo) = q11EdgeS000G011082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G011082F02AtanValue_exact : atanI q11EdgeS000G011082F02AtanArgument = q11EdgeS000G011082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G011082F02AtanArgument q11EdgeS000G011082F02AtanMagnitude q11EdgeS000G011082F02AtanPositive q11EdgeS000G011082F02AtanValue
    q11EdgeS000G011082F02AtanMagnitude_exact q11EdgeS000G011082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F02AtanArgument = N3.frac (6133228527748511426269) (25249019025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt7 : (0 : Int) * 25249019025000000000 ≤ (6133228527748511426269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133228527748511426269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G011082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082F02AtanPositive.lo = N3.frac (4620134354136651275073289749960261473299295366895043093642860620469790932642408688118023867521804189503412669047338271799403792458931884831663376187249522392694500578509280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4ea28b9e5cecd54
  have hBridge10 : q11EdgeS000G011082F02AtanPositive.hi = N3.frac (4620134354139333372779551306520136249543399114064743377595315873092502662549578056333326749120824618651932440101347415976447551446612974730668063092818914737708185666875468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86fa86e766a0b936
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1722582428205 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4620134354136651275073289749960261473299295366895043093642860620469790932642408688118023867521804189503412669047338271799403792458931884831663376187249522392694500578509280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1116625190849300868382228045122644195342467714128366823412514428468498940645049368295786783540797360349813320138508629302668368640118651371124044878345549760112748749737951232 rfl
  have hInt13 : (4620134354136651275073289749960261473299295366895043093642860620469790932642408688118023867521804189503412669047338271799403792458931884831663376187249522392694500578509280557 : Int) * 1099511627776 < ((1722582428205 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1832372407804333342312654552749339880889505105151830245432982765049307996535921938198551242635609694827420493592010238669535457782069499230619625626923288639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G011082F02AtanPositive.lo) = N3.frac (1722582428205) 1099511627776 := root129_rdn_cert (1722582428205 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1722582428207 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4620134354139333372779551306520136249543399114064743377595315873092502662549578056333326749120824618651932440101347415976447551446612974730668063092818914737708185666875468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1116625207061586618446751482128946691888807009461655557566084572391345422397265441603798537531441437685020831298045137457529628646365242565215351762267399865878453218101428223 rfl
  have hInt17 : (4620134354139333372779551306520136249543399114064743377595315873092502662549578056333326749120824618651932440101347415976447551446612974730668063092818914737708185666875468499 : Int) * 1099511627776 ≤ (1722582428207 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1832372391592047592248131115743037384343165809818541511279412621126461514783705864890539488644965617492212982432473730514674197775822908036528318743001438534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G011082F02AtanPositive.hi) = N3.frac (1722582428207) 1099511627776 := root129_rup_cert (1722582428207 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G011082F02AtanValue.lo = N3.frac (1722582428205) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G011082F02AtanValue.hi = N3.frac (1722582428207) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722582428205 : Int) * 1099511627776 = (1722582428205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G011082F02AtanPositive.lo) = q11EdgeS000G011082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722582428207 : Int) * 1099511627776 = (1722582428207 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G011082F02AtanPositive.hi) = q11EdgeS000G011082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G011082F02 : EV := ⟨⟨((3220245531885 : Rat) / 1099511627776), ((402530691499 : Rat) / 137438953472)⟩, ⟨((874391245497 : Rat) / 549755813888), ((3497564982031 : Rat) / 2199023255552)⟩, ⟨((1722582428205 : Rat) / 1099511627776), ((1722582428207 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G011082F02AtU_exact : edge q11EdgeS000G011082F02U q11EdgeS000G011082Y = q11EdgeS000G011082F02 := by
  refine q11Edge082_exact q11EdgeS000G011082F02U q11EdgeS000G011082Y q11EdgeS000G011082F02LogArgument q11EdgeS000G011082F02AtanArgument q11EdgeS000G011082F02LogValue q11EdgeS000G011082F02AtanValue q11EdgeS000G011082F02
    q11EdgeS000G011082F02LogArgument_exact q11EdgeS000G011082F02AtanArgument_exact q11EdgeS000G011082F02LogValue_exact q11EdgeS000G011082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F02U = N3.frac (6133228527748511426269) (1250097254127377405000) := rfl
  have hBridge5 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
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
  have hInt17 : 0 < (1250097254127377405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250097254127377404999 rfl
  have hInt18 : (0 : Int) * 1250097254127377405000 ≤ (6133228527748511426269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133228527748511426269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G011082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250019450825475481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250019450825475480 rfl
  have hInt22 : (0 : Int) * 250019450825475481 ≤ (5049803805000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5049803805000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G011082F02LogValue.lo = N3.frac (874391245497) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G011082F02LogValue.hi = N3.frac (3497564982031) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (874391245497 : Int) * (549755813888 : Int) = (874391245497 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F02LogValue.lo) = N3.frac (874391245497) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497564982031 : Int) * (2199023255552 : Int) = (3497564982031 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F02LogValue.hi) = N3.frac (3497564982031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G011082F02AtanValue.lo = N3.frac (1722582428205) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G011082F02AtanValue.hi = N3.frac (1722582428207) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((874391245497 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (324635431609 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F02LogValue.lo) - (1 : Rat)) = N3.frac (324635431609) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687248233381950332508716400640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6133228527748511426269 : Int) * (324635431609 : Int) * (687248233381950332508716400640000 : Int) = (1991063290262269639874104995536821 : Int) * 1250097254127377405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F02LogValue.lo) - (1 : Rat))) = N3.frac (1991063290262269639874104995536821) (687248233381950332508716400640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5049803805000000 : Int) * (1722582428205 : Int) * (4295301458637189578179477504 : Int) = (135917239068371067500390625 : Int) * 250019450825475481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G011082Y * q11EdgeS000G011082F02AtanValue.lo) = N3.frac (135917239068371067500390625) (4295301458637189578179477504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687248233381950332508716400640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687248233381950332508716400640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1991063290262269639874104995536821 : Int) * 4295301458637189578179477504 + (135917239068371067500390625 : Int) * 687248233381950332508716400640000) * (687248233381950332508716400640000 : Int) = (2012810048513209010674167495536821 : Int) * 687248233381950332508716400640000 * 4295301458637189578179477504 := rfl
  have hBridge57 : ((q11EdgeS000G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F02AtanValue.lo)) = N3.frac (2012810048513209010674167495536821) (687248233381950332508716400640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497564982031 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298541726479 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298541726479) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6133228527748511426269 : Int) * (1298541726479 : Int) * (2748992933527801330034865602560000 : Int) = (7964253161312807386189605973476851 : Int) * 1250097254127377405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F02LogValue.hi) - (1 : Rat))) = N3.frac (7964253161312807386189605973476851) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5049803805000000 : Int) * (1722582428207 : Int) * (4295301458637189578179477504 : Int) = (135917239068528873869296875 : Int) * 250019450825475481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G011082Y * q11EdgeS000G011082F02AtanValue.hi) = N3.frac (135917239068528873869296875) (4295301458637189578179477504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7964253161312807386189605973476851 : Int) * 4295301458637189578179477504 + (135917239068528873869296875 : Int) * 2748992933527801330034865602560000) * (2748992933527801330034865602560000 : Int) = (8051240194316665865465955973476851 : Int) * 2748992933527801330034865602560000 * 4295301458637189578179477504 := rfl
  have hBridge77 : ((q11EdgeS000G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F02AtanValue.hi)) = N3.frac (8051240194316665865465955973476851) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687248233381950332508716400640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3220245531885 : Int) * 687248233381950332508716400640000 ≤ (2012810048513209010674167495536821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 562707095480410193779718247940096 rfl
  have hInt80 : (2012810048513209010674167495536821 : Int) * 1099511627776 < ((3220245531885 : Int)+1) * 687248233381950332508716400640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124541137901540138728998152699903 rfl
  have hBridge81 : (rdn ((q11EdgeS000G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F02AtanValue.lo))) = N3.frac (3220245531885) 1099511627776 := root129_rdn_cert (3220245531885 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748992933527801330034865602560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3220245531992 : Int)-1) * 2748992933527801330034865602560000 < (8051240194316665865465955973476851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 941535316885928215469153767653375 rfl
  have hInt84 : (8051240194316665865465955973476851 : Int) * 1099511627776 ≤ (3220245531992 : Int) * 2748992933527801330034865602560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1807457616641873114565711834906624 rfl
  have hBridge85 : (rup ((q11EdgeS000G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F02AtanValue.hi))) = N3.frac (3220245531992) 1099511627776 := root129_rup_cert (3220245531992 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G011082F02.g.lo = N3.frac (3220245531885) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3220245531885 : Int) * 1099511627776 = (3220245531885 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F02AtanValue.lo))) = q11EdgeS000G011082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G011082F02.g.hi = N3.frac (402530691499) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3220245531992 : Int) * 137438953472 = (402530691499 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F02AtanValue.hi))) = q11EdgeS000G011082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G011082F02.l.lo = N3.frac (874391245497) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (874391245497 : Int) * 549755813888 = (874391245497 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F02LogValue.lo) = q11EdgeS000G011082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G011082F02.l.hi = N3.frac (3497564982031) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497564982031 : Int) * 2199023255552 = (3497564982031 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F02LogValue.hi) = q11EdgeS000G011082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G011082F02.a.lo = N3.frac (1722582428205) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722582428205 : Int) * 1099511627776 = (1722582428205 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G011082F02AtanValue.lo = q11EdgeS000G011082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G011082F02.a.hi = N3.frac (1722582428207) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722582428207 : Int) * 1099511627776 = (1722582428207 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G011082F02AtanValue.hi = q11EdgeS000G011082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G011082F02_exact : edge (q11EdgeS000G011082X + frequencyEdge 2) q11EdgeS000G011082Y = q11EdgeS000G011082F02 := by
  rw [q11EdgeS000G011082F02U_exact]
  exact q11EdgeS000G011082F02AtU_exact

end Li2Lean.P0.Q11Data
end
