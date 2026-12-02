/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G017.Coordinates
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
def q11EdgeS001G017082E0U : Rat := ((3007634355654167670289 : Rat) / 1252434383128044805000)
def q11EdgeS001G017082E0LogArgument : Rat := ((9061822103013485045986578698041337813343521 : Rat) / 1568591884041326121709456102087488025000000)
def q11EdgeS001G017082E0AtanArgument : Rat := ((3007634355654167670289 : Rat) / 126323733725000000000)
theorem q11EdgeS001G017082E0U_exact : q11EdgeS001G017082X = q11EdgeS001G017082E0U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : q11EdgeS001G017082E0U = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007634355654167670289 : Int) * 1252434383128044805000 = (3007634355654167670289 : Int) * 1252434383128044805000 := rfl
  have hBridge6 : q11EdgeS001G017082X = q11EdgeS001G017082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G017082E0LogArgument_exact : q11EdgeS001G017082E0U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082E0LogArgument := by
  have hBridge1 : q11EdgeS001G017082E0U = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hInt2 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007634355654167670289 : Int) * (3007634355654167670289 : Int) * (1568591884041326121709456102087488025000000 : Int) = (9045864417311260343610953698041337813343521 : Int) * 1252434383128044805000 * 1252434383128044805000 := rfl
  have hBridge6 : (q11EdgeS001G017082E0U * q11EdgeS001G017082E0U) = N3.frac (9045864417311260343610953698041337813343521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E0U ^ 2) = (q11EdgeS001G017082E0U * q11EdgeS001G017082E0U) := pow_two q11EdgeS001G017082E0U
  have hBridge8 : (q11EdgeS001G017082E0U ^ 2) = N3.frac (9045864417311260343610953698041337813343521) (1568591884041326121709456102087488025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt10 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25264746745000000 : Int) * (25264746745000000 : Int) * (62743675361653044868378244083499521 : Int) = (638307428088988095025000000000000 : Int) * 250486876625608961 * 250486876625608961 := rfl
  have hBridge14 : (q11EdgeS001G017082Y * q11EdgeS001G017082Y) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G017082Y ^ 2) = (q11EdgeS001G017082Y * q11EdgeS001G017082Y) := pow_two q11EdgeS001G017082Y
  have hBridge16 : (q11EdgeS001G017082Y ^ 2) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := hBridge15.trans hBridge14
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9045864417311260343610953698041337813343521 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 1568591884041326121709456102087488025000000) * (1568591884041326121709456102087488025000000 : Int) = (9061822103013485045986578698041337813343521 : Int) * 1568591884041326121709456102087488025000000 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082E0U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (9061822103013485045986578698041337813343521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082E0LogArgument = N3.frac (9061822103013485045986578698041337813343521) (1568591884041326121709456102087488025000000) := rfl
  have hInt23 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9061822103013485045986578698041337813343521 : Int) * 1568591884041326121709456102087488025000000 = (9061822103013485045986578698041337813343521 : Int) * 1568591884041326121709456102087488025000000 := rfl
  have hBridge26 : ((q11EdgeS001G017082E0U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082E0AtanArgument_exact : q11EdgeS001G017082E0U / q11EdgeS001G017082Y = q11EdgeS001G017082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G017082E0U = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007634355654167670289 : Int) * 250486876625608961 * (126323733725000000000 : Int) = (3007634355654167670289 : Int) * 1252434383128044805000 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082E0U / q11EdgeS001G017082Y) = N3.frac (3007634355654167670289) (126323733725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082E0AtanArgument = N3.frac (3007634355654167670289) (126323733725000000000) := rfl
  have hInt10 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007634355654167670289 : Int) * 126323733725000000000 = (3007634355654167670289 : Int) * 126323733725000000000 := rfl
  have hBridge13 : (q11EdgeS001G017082E0U / q11EdgeS001G017082Y) = q11EdgeS001G017082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082E0LogK : Int := 3
def q11EdgeS001G017082E0LogDown : Rat := ((396995343103 : Rat) / 549755813888)
def q11EdgeS001G017082E0LogUp : Rat := ((793990686207 : Rat) / 1099511627776)
def q11EdgeS001G017082E0LogY : Rat := ((-152760470785 : Rat) / 946751156991)
theorem q11EdgeS001G017082E0LogK_exact : logRed q11EdgeS001G017082E0LogArgument = q11EdgeS001G017082E0LogK := by
  have hBridge1 : q11EdgeS001G017082E0LogArgument = N3.frac (9061822103013485045986578698041337813343521) (1568591884041326121709456102087488025000000) := rfl
  have hInt2 : (1568591884041326121709456102087488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (642863879385139115284784269333352388398881 : Int) * 9061822103013485045986578698041337813343521 + (-3713852003640591088051800566261973547359457 : Int) * 1568591884041326121709456102087488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082E0LogArgument.num = (9061822103013485045986578698041337813343521 : Int) ∧ q11EdgeS001G017082E0LogArgument.den = (1568591884041326121709456102087488025000000 : Nat) := N3.canonical hInt2 (642863879385139115284784269333352388398881) (-3713852003640591088051800566261973547359457) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9061822103013485045986578698041337813343521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9061822103013485045986578698041337813343521 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9061822103013485045986578698041337813343521 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1568591884041326121709456102087488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1568591884041326121709456102087488025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1568591884041326121709456102087488025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6274367536165304486837824408349952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9061822103013485045986578698041337813343521 : Int) * 1 * (6274367536165304486837824408349952100000000 : Int) = (9061822103013485045986578698041337813343521 : Int) * 1568591884041326121709456102087488025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G017082E0LogArgument / pow2z (2 : Int)) = N3.frac (9061822103013485045986578698041337813343521) (6274367536165304486837824408349952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6274367536165304486837824408349952100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6274367536165304486837824408349952099999999 rfl
  have hInt41 : (4 : Int) * 6274367536165304486837824408349952100000000 < (9061822103013485045986578698041337813343521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2087996164379237190608438460724205040030562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G017082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G017082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9061822103013485045986578698041337813343521 : Int) - (Nat.log2 1568591884041326121709456102087488025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G017082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G017082E0LogDown_exact : rdn (q11EdgeS001G017082E0LogArgument / pow2z q11EdgeS001G017082E0LogK) = q11EdgeS001G017082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G017082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G017082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E0LogArgument = N3.frac (9061822103013485045986578698041337813343521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12548735072330608973675648816699904200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9061822103013485045986578698041337813343521 : Int) * 1 * (12548735072330608973675648816699904200000000 : Int) = (9061822103013485045986578698041337813343521 : Int) * 1568591884041326121709456102087488025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082E0LogArgument / pow2z q11EdgeS001G017082E0LogK) = N3.frac (9061822103013485045986578698041337813343521) (12548735072330608973675648816699904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12548735072330608973675648816699904200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793990686206 : Int) * 12548735072330608973675648816699904200000000 ≤ (9061822103013485045986578698041337813343521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3813235084747566088729273953573762573239296 rfl
  have hInt18 : (9061822103013485045986578698041337813343521 : Int) * 1099511627776 < ((793990686206 : Int)+1) * 12548735072330608973675648816699904200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8735499987583042884946374863126141626760703 rfl
  have hBridge19 : (rdn (q11EdgeS001G017082E0LogArgument / pow2z q11EdgeS001G017082E0LogK)) = N3.frac (793990686206) 1099511627776 := root129_rdn_cert (793990686206 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082E0LogDown = N3.frac (396995343103) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793990686206 : Int) * 549755813888 = (396995343103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G017082E0LogArgument / pow2z q11EdgeS001G017082E0LogK)) = q11EdgeS001G017082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082E0LogUp_exact : rup (q11EdgeS001G017082E0LogArgument / pow2z q11EdgeS001G017082E0LogK) = q11EdgeS001G017082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G017082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G017082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E0LogArgument = N3.frac (9061822103013485045986578698041337813343521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12548735072330608973675648816699904200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9061822103013485045986578698041337813343521 : Int) * 1 * (12548735072330608973675648816699904200000000 : Int) = (9061822103013485045986578698041337813343521 : Int) * 1568591884041326121709456102087488025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082E0LogArgument / pow2z q11EdgeS001G017082E0LogK) = N3.frac (9061822103013485045986578698041337813343521) (12548735072330608973675648816699904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12548735072330608973675648816699904200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793990686207 : Int)-1) * 12548735072330608973675648816699904200000000 < (9061822103013485045986578698041337813343521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3813235084747566088729273953573762573239295 rfl
  have hInt18 : (9061822103013485045986578698041337813343521 : Int) * 1099511627776 ≤ (793990686207 : Int) * 12548735072330608973675648816699904200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8735499987583042884946374863126141626760704 rfl
  have hBridge19 : (rup (q11EdgeS001G017082E0LogArgument / pow2z q11EdgeS001G017082E0LogK)) = N3.frac (793990686207) 1099511627776 := root129_rup_cert (793990686207 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082E0LogUp = N3.frac (793990686207) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793990686207 : Int) * 1099511627776 = (793990686207 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G017082E0LogArgument / pow2z q11EdgeS001G017082E0LogK)) = q11EdgeS001G017082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082E0LogY_exact : logCoordinate q11EdgeS001G017082E0LogDown = q11EdgeS001G017082E0LogY := by
  have hBridge1 : q11EdgeS001G017082E0LogDown = N3.frac (396995343103) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((396995343103 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-152760470785 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082E0LogDown - (1 : Rat)) = N3.frac (-152760470785) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((396995343103 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (946751156991 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082E0LogDown + (1 : Rat)) = N3.frac (946751156991) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-152760470785 : Int) * 549755813888 * (946751156991 : Int) = (-152760470785 : Int) * 549755813888 * (946751156991 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082E0LogDown - (1 : Rat)) / (q11EdgeS001G017082E0LogDown + (1 : Rat))) = N3.frac (-152760470785) (946751156991) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082E0LogDown = ((q11EdgeS001G017082E0LogDown - (1 : Rat)) / (q11EdgeS001G017082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082E0LogDown = N3.frac (-152760470785) (946751156991) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082E0LogY = N3.frac (-152760470785) (946751156991) := rfl
  have hInt23 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-152760470785 : Int) * 946751156991 = (-152760470785 : Int) * 946751156991 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082E0LogDown = q11EdgeS001G017082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082E0LogH0 : Rat := ((44942918372168351567852932906938132510922109910864411267171821345151461513754655675711974201047368626657390207544466730652 : Rat) / 44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877)
def q11EdgeS001G017082E0LogH1 : Rat := ((16831179542107723165392513469731788413900105950654595542350655230996927659584256735290498926169679 : Rat) / 49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517)
def q11EdgeS001G017082E0LogH2 : Rat := ((56503031242395347485152509630629304924055317683435017156408004815294964832 : Rat) / 277252707982600305250154925328363763228086267513779183703925642063188774785)
def q11EdgeS001G017082E0LogH3 : Rat := ((9020401145525117607847412235423203345139538588471 : Rat) / 61863445330301357766131295694651646017596094981197)
def q11EdgeS001G017082E0LogH4 : Rat := ((1118859682090206884062324 : Rat) / 9859715285901768409914891)
def q11EdgeS001G017082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082E0LogP1 : Rat := ((23335761434454838516225 : Rat) / 896337753263797128174081)
def q11EdgeS001G017082E0LogP2 : Rat := ((544557761725789742567449154609141759588250625 : Rat) / 803421367925991659300406437592878519709040194561)
def q11EdgeS001G017082E0LogP3 : Rat := ((12707670014913731402140433427709616912703951312153201831218428890625 : Rat) / 720136903850909883766636169684061722670353941594231645984222446917373441)
def q11EdgeS001G017082E0LogP4 : Rat := ((296543155855801995865363756646718248831728844646295813360079594266712622236737547812890625 : Rat) / 645485894440071659348922160586861291671210152593209840603205355606096340742333067821100733982721)
def q11EdgeS001G017082E0LogP5 : Rat := ((6920060340071354729261314908594644509694558838256661099764262073750648054257242472238420741867116415803212890625 : Rat) / 578573376385886349529963234232794541888738644880541790637711695867576269827658679476763746288124556168611838297734054401)
def q11EdgeS001G017082E0LogP6 : Rat := ((161484877207937554476495227647794993551587784866204451655435512892438690255950084680478701861661298453357026473021808649009668212890625 : Rat) / 518597160287974626579638322219875671335944386299293838751435278029417928571324856042962591297871124847618252410127784865502870834487402252180481)
theorem q11EdgeS001G017082E0LogH6_exact : hsum (q11EdgeS001G017082E0LogY ^ 2) 6 0 = q11EdgeS001G017082E0LogH6 := by
  have hBridge1 : q11EdgeS001G017082E0LogY = N3.frac (-152760470785) (946751156991) := rfl
  have hInt2 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152760470785 : Int) * (-152760470785 : Int) * (896337753263797128174081 : Int) = (23335761434454838516225 : Int) * 946751156991 * 946751156991 := rfl
  have hBridge6 : (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) = N3.frac (23335761434454838516225) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E0LogY ^ 2) = (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) := pow_two q11EdgeS001G017082E0LogY
  have hBridge8 : (q11EdgeS001G017082E0LogY ^ 2) = N3.frac (23335761434454838516225) (896337753263797128174081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082E0LogH5_exact : hsum (q11EdgeS001G017082E0LogY ^ 2) 5 1 = q11EdgeS001G017082E0LogH5 := by
  have hBridge1 : q11EdgeS001G017082E0LogY = N3.frac (-152760470785) (946751156991) := rfl
  have hInt2 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152760470785 : Int) * (-152760470785 : Int) * (896337753263797128174081 : Int) = (23335761434454838516225 : Int) * 946751156991 * 946751156991 := rfl
  have hBridge6 : (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) = N3.frac (23335761434454838516225) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E0LogY ^ 2) = (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) := pow_two q11EdgeS001G017082E0LogY
  have hBridge8 : (q11EdgeS001G017082E0LogY ^ 2) = N3.frac (23335761434454838516225) (896337753263797128174081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23335761434454838516225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 896337753263797128174081 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH6)) = q11EdgeS001G017082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082E0LogY ^ 2) 5 0 q11EdgeS001G017082E0LogH6 q11EdgeS001G017082E0LogH5 q11EdgeS001G017082E0LogH6_exact hBridge32
theorem q11EdgeS001G017082E0LogH4_exact : hsum (q11EdgeS001G017082E0LogY ^ 2) 4 2 = q11EdgeS001G017082E0LogH4 := by
  have hBridge1 : q11EdgeS001G017082E0LogY = N3.frac (-152760470785) (946751156991) := rfl
  have hInt2 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152760470785 : Int) * (-152760470785 : Int) * (896337753263797128174081 : Int) = (23335761434454838516225 : Int) * 946751156991 * 946751156991 := rfl
  have hBridge6 : (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) = N3.frac (23335761434454838516225) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E0LogY ^ 2) = (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) := pow_two q11EdgeS001G017082E0LogY
  have hBridge8 : (q11EdgeS001G017082E0LogY ^ 2) = N3.frac (23335761434454838516225) (896337753263797128174081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E0LogH4 = N3.frac (1118859682090206884062324) (9859715285901768409914891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9859715285901768409914891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23335761434454838516225 : Int) * (1 : Int) * (9859715285901768409914891 : Int) = (23335761434454838516225 : Int) * 896337753263797128174081 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH5) = N3.frac (23335761434454838516225) (9859715285901768409914891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9859715285901768409914891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9859715285901768409914891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9859715285901768409914891 + (23335761434454838516225 : Int) * 9) * (9859715285901768409914891 : Int) = (1118859682090206884062324 : Int) * 9 * 9859715285901768409914891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH5)) = N3.frac (1118859682090206884062324) (9859715285901768409914891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9859715285901768409914891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9859715285901768409914891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1118859682090206884062324 : Int) * 9859715285901768409914891 = (1118859682090206884062324 : Int) * 9859715285901768409914891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH5)) = q11EdgeS001G017082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082E0LogY ^ 2) 4 1 q11EdgeS001G017082E0LogH5 q11EdgeS001G017082E0LogH4 q11EdgeS001G017082E0LogH5_exact hBridge32
theorem q11EdgeS001G017082E0LogH3_exact : hsum (q11EdgeS001G017082E0LogY ^ 2) 3 3 = q11EdgeS001G017082E0LogH3 := by
  have hBridge1 : q11EdgeS001G017082E0LogY = N3.frac (-152760470785) (946751156991) := rfl
  have hInt2 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152760470785 : Int) * (-152760470785 : Int) * (896337753263797128174081 : Int) = (23335761434454838516225 : Int) * 946751156991 * 946751156991 := rfl
  have hBridge6 : (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) = N3.frac (23335761434454838516225) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E0LogY ^ 2) = (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) := pow_two q11EdgeS001G017082E0LogY
  have hBridge8 : (q11EdgeS001G017082E0LogY ^ 2) = N3.frac (23335761434454838516225) (896337753263797128174081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E0LogH3 = N3.frac (9020401145525117607847412235423203345139538588471) (61863445330301357766131295694651646017596094981197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082E0LogH4 = N3.frac (1118859682090206884062324) (9859715285901768409914891) := rfl
  have hInt19 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9859715285901768409914891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8837635047185908252304470813521663716799442140171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23335761434454838516225 : Int) * (1118859682090206884062324 : Int) * (8837635047185908252304470813521663716799442140171 : Int) = (26109442619887050791848774557362804048585206900 : Int) * 896337753263797128174081 * 9859715285901768409914891 := rfl
  have hBridge23 : ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH4) = N3.frac (26109442619887050791848774557362804048585206900) (8837635047185908252304470813521663716799442140171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8837635047185908252304470813521663716799442140171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61863445330301357766131295694651646017596094981197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8837635047185908252304470813521663716799442140171 + (26109442619887050791848774557362804048585206900 : Int) * 7) * (61863445330301357766131295694651646017596094981197 : Int) = (9020401145525117607847412235423203345139538588471 : Int) * 7 * 8837635047185908252304470813521663716799442140171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH4)) = N3.frac (9020401145525117607847412235423203345139538588471) (61863445330301357766131295694651646017596094981197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61863445330301357766131295694651646017596094981197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61863445330301357766131295694651646017596094981197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9020401145525117607847412235423203345139538588471 : Int) * 61863445330301357766131295694651646017596094981197 = (9020401145525117607847412235423203345139538588471 : Int) * 61863445330301357766131295694651646017596094981197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH4)) = q11EdgeS001G017082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082E0LogY ^ 2) 3 2 q11EdgeS001G017082E0LogH4 q11EdgeS001G017082E0LogH3 q11EdgeS001G017082E0LogH4_exact hBridge32
theorem q11EdgeS001G017082E0LogH2_exact : hsum (q11EdgeS001G017082E0LogY ^ 2) 2 4 = q11EdgeS001G017082E0LogH2 := by
  have hBridge1 : q11EdgeS001G017082E0LogY = N3.frac (-152760470785) (946751156991) := rfl
  have hInt2 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152760470785 : Int) * (-152760470785 : Int) * (896337753263797128174081 : Int) = (23335761434454838516225 : Int) * 946751156991 * 946751156991 := rfl
  have hBridge6 : (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) = N3.frac (23335761434454838516225) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E0LogY ^ 2) = (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) := pow_two q11EdgeS001G017082E0LogY
  have hBridge8 : (q11EdgeS001G017082E0LogY ^ 2) = N3.frac (23335761434454838516225) (896337753263797128174081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E0LogH2 = N3.frac (56503031242395347485152509630629304924055317683435017156408004815294964832) (277252707982600305250154925328363763228086267513779183703925642063188774785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082E0LogH3 = N3.frac (9020401145525117607847412235423203345139538588471) (61863445330301357766131295694651646017596094981197) := rfl
  have hInt19 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61863445330301357766131295694651646017596094981197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55450541596520061050030985065672752645617253502755836740785128412637754957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23335761434454838516225 : Int) * (9020401145525117607847412235423203345139538588471 : Int) * (55450541596520061050030985065672752645617253502755836740785128412637754957 : Int) = (210497929175057287024304912991310455687612836135836083124575280531441975 : Int) * 896337753263797128174081 * 61863445330301357766131295694651646017596094981197 := rfl
  have hBridge23 : ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH3) = N3.frac (210497929175057287024304912991310455687612836135836083124575280531441975) (55450541596520061050030985065672752645617253502755836740785128412637754957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55450541596520061050030985065672752645617253502755836740785128412637754957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (277252707982600305250154925328363763228086267513779183703925642063188774785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55450541596520061050030985065672752645617253502755836740785128412637754957 + (210497929175057287024304912991310455687612836135836083124575280531441975 : Int) * 5) * (277252707982600305250154925328363763228086267513779183703925642063188774785 : Int) = (56503031242395347485152509630629304924055317683435017156408004815294964832 : Int) * 5 * 55450541596520061050030985065672752645617253502755836740785128412637754957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH3)) = N3.frac (56503031242395347485152509630629304924055317683435017156408004815294964832) (277252707982600305250154925328363763228086267513779183703925642063188774785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (277252707982600305250154925328363763228086267513779183703925642063188774785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (277252707982600305250154925328363763228086267513779183703925642063188774785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56503031242395347485152509630629304924055317683435017156408004815294964832 : Int) * 277252707982600305250154925328363763228086267513779183703925642063188774785 = (56503031242395347485152509630629304924055317683435017156408004815294964832 : Int) * 277252707982600305250154925328363763228086267513779183703925642063188774785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH3)) = q11EdgeS001G017082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082E0LogY ^ 2) 2 3 q11EdgeS001G017082E0LogH3 q11EdgeS001G017082E0LogH2 q11EdgeS001G017082E0LogH3_exact hBridge32
theorem q11EdgeS001G017082E0LogH1_exact : hsum (q11EdgeS001G017082E0LogY ^ 2) 1 5 = q11EdgeS001G017082E0LogH1 := by
  have hBridge1 : q11EdgeS001G017082E0LogY = N3.frac (-152760470785) (946751156991) := rfl
  have hInt2 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152760470785 : Int) * (-152760470785 : Int) * (896337753263797128174081 : Int) = (23335761434454838516225 : Int) * 946751156991 * 946751156991 := rfl
  have hBridge6 : (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) = N3.frac (23335761434454838516225) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E0LogY ^ 2) = (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) := pow_two q11EdgeS001G017082E0LogY
  have hBridge8 : (q11EdgeS001G017082E0LogY ^ 2) = N3.frac (23335761434454838516225) (896337753263797128174081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E0LogH1 = N3.frac (16831179542107723165392513469731788413900105950654595542350655230996927659584256735290498926169679) (49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082E0LogH2 = N3.frac (56503031242395347485152509630629304924055317683435017156408004815294964832) (277252707982600305250154925328363763228086267513779183703925642063188774785) := rfl
  have hInt19 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (277252707982600305250154925328363763228086267513779183703925642063188774785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23335761434454838516225 : Int) * (56503031242395347485152509630629304924055317683435017156408004815294964832 : Int) * (49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517 : Int) = (263708251479217242103511348002348594339045367428876300201717770440454913864374661215580087279840 : Int) * 896337753263797128174081 * 277252707982600305250154925328363763228086267513779183703925642063188774785 := rfl
  have hBridge23 : ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH2) = N3.frac (263708251479217242103511348002348594339045367428876300201717770440454913864374661215580087279840) (49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517 + (263708251479217242103511348002348594339045367428876300201717770440454913864374661215580087279840 : Int) * 3) * (49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517 : Int) = (16831179542107723165392513469731788413900105950654595542350655230996927659584256735290498926169679 : Int) * 3 * 49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH2)) = N3.frac (16831179542107723165392513469731788413900105950654595542350655230996927659584256735290498926169679) (49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16831179542107723165392513469731788413900105950654595542350655230996927659584256735290498926169679 : Int) * 49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517 = (16831179542107723165392513469731788413900105950654595542350655230996927659584256735290498926169679 : Int) * 49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH2)) = q11EdgeS001G017082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082E0LogY ^ 2) 1 4 q11EdgeS001G017082E0LogH2 q11EdgeS001G017082E0LogH1 q11EdgeS001G017082E0LogH2_exact hBridge32
theorem q11EdgeS001G017082E0LogH0_exact : hsum (q11EdgeS001G017082E0LogY ^ 2) 0 6 = q11EdgeS001G017082E0LogH0 := by
  have hBridge1 : q11EdgeS001G017082E0LogY = N3.frac (-152760470785) (946751156991) := rfl
  have hInt2 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152760470785 : Int) * (-152760470785 : Int) * (896337753263797128174081 : Int) = (23335761434454838516225 : Int) * 946751156991 * 946751156991 := rfl
  have hBridge6 : (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) = N3.frac (23335761434454838516225) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E0LogY ^ 2) = (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) := pow_two q11EdgeS001G017082E0LogY
  have hBridge8 : (q11EdgeS001G017082E0LogY ^ 2) = N3.frac (23335761434454838516225) (896337753263797128174081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E0LogH0 = N3.frac (44942918372168351567852932906938132510922109910864411267171821345151461513754655675711974201047368626657390207544466730652) (44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082E0LogH1 = N3.frac (16831179542107723165392513469731788413900105950654595542350655230996927659584256735290498926169679) (49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517) := rfl
  have hInt19 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23335761434454838516225 : Int) * (16831179542107723165392513469731788413900105950654595542350655230996927659584256735290498926169679 : Int) * (44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877 : Int) = (392768390455102654045763871012952785489234255062693388068020763348088737024937356001165736861777801674278658618944541775 : Int) * 896337753263797128174081 * 49702413871885517769867006365188319458683181749677157726446812381669418237159646222224756516669517 := rfl
  have hBridge23 : ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH1) = N3.frac (392768390455102654045763871012952785489234255062693388068020763348088737024937356001165736861777801674278658618944541775) (44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877 + (392768390455102654045763871012952785489234255062693388068020763348088737024937356001165736861777801674278658618944541775 : Int) * 1) * (44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877 : Int) = (44942918372168351567852932906938132510922109910864411267171821345151461513754655675711974201047368626657390207544466730652 : Int) * 1 * 44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH1)) = N3.frac (44942918372168351567852932906938132510922109910864411267171821345151461513754655675711974201047368626657390207544466730652) (44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44942918372168351567852932906938132510922109910864411267171821345151461513754655675711974201047368626657390207544466730652 : Int) * 44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877 = (44942918372168351567852932906938132510922109910864411267171821345151461513754655675711974201047368626657390207544466730652 : Int) * 44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082E0LogY ^ 2) * q11EdgeS001G017082E0LogH1)) = q11EdgeS001G017082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082E0LogY ^ 2) 0 5 q11EdgeS001G017082E0LogH1 q11EdgeS001G017082E0LogH0 q11EdgeS001G017082E0LogH1_exact hBridge32
theorem q11EdgeS001G017082E0LogP0_exact : (q11EdgeS001G017082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082E0LogP0 := by
  have hBridge1 : q11EdgeS001G017082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082E0LogP1_exact : (q11EdgeS001G017082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082E0LogP1 := by
  have hBridge1 : q11EdgeS001G017082E0LogP1 = N3.frac (23335761434454838516225) (896337753263797128174081) := rfl
  have hBridge2 : q11EdgeS001G017082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082E0LogY = N3.frac (-152760470785) (946751156991) := rfl
  have hInt4 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152760470785 : Int) * (-152760470785 : Int) * (896337753263797128174081 : Int) = (23335761434454838516225 : Int) * 946751156991 * 946751156991 := rfl
  have hBridge8 : (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) = N3.frac (23335761434454838516225) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E0LogY ^ 2) = (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) := pow_two q11EdgeS001G017082E0LogY
  have hBridge10 : (q11EdgeS001G017082E0LogY ^ 2) = N3.frac (23335761434454838516225) (896337753263797128174081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23335761434454838516225 : Int) * (896337753263797128174081 : Int) = (23335761434454838516225 : Int) * 1 * 896337753263797128174081 := rfl
  have hBridge15 : (q11EdgeS001G017082E0LogP0 * (q11EdgeS001G017082E0LogY ^ 2)) = N3.frac (23335761434454838516225) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23335761434454838516225 : Int) * 896337753263797128174081 = (23335761434454838516225 : Int) * 896337753263797128174081 := rfl
  have hBridge19 : (q11EdgeS001G017082E0LogP0 * (q11EdgeS001G017082E0LogY ^ 2)) = q11EdgeS001G017082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E0LogY ^ 2) 0 q11EdgeS001G017082E0LogP0 q11EdgeS001G017082E0LogP1 q11EdgeS001G017082E0LogP0_exact hBridge19
theorem q11EdgeS001G017082E0LogP2_exact : (q11EdgeS001G017082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082E0LogP2 := by
  have hBridge1 : q11EdgeS001G017082E0LogP2 = N3.frac (544557761725789742567449154609141759588250625) (803421367925991659300406437592878519709040194561) := rfl
  have hBridge2 : q11EdgeS001G017082E0LogP1 = N3.frac (23335761434454838516225) (896337753263797128174081) := rfl
  have hBridge3 : q11EdgeS001G017082E0LogY = N3.frac (-152760470785) (946751156991) := rfl
  have hInt4 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152760470785 : Int) * (-152760470785 : Int) * (896337753263797128174081 : Int) = (23335761434454838516225 : Int) * 946751156991 * 946751156991 := rfl
  have hBridge8 : (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) = N3.frac (23335761434454838516225) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E0LogY ^ 2) = (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) := pow_two q11EdgeS001G017082E0LogY
  have hBridge10 : (q11EdgeS001G017082E0LogY ^ 2) = N3.frac (23335761434454838516225) (896337753263797128174081) := hBridge9.trans hBridge8
  have hInt11 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (803421367925991659300406437592878519709040194561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23335761434454838516225 : Int) * (23335761434454838516225 : Int) * (803421367925991659300406437592878519709040194561 : Int) = (544557761725789742567449154609141759588250625 : Int) * 896337753263797128174081 * 896337753263797128174081 := rfl
  have hBridge15 : (q11EdgeS001G017082E0LogP1 * (q11EdgeS001G017082E0LogY ^ 2)) = N3.frac (544557761725789742567449154609141759588250625) (803421367925991659300406437592878519709040194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (803421367925991659300406437592878519709040194561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (803421367925991659300406437592878519709040194561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (544557761725789742567449154609141759588250625 : Int) * 803421367925991659300406437592878519709040194561 = (544557761725789742567449154609141759588250625 : Int) * 803421367925991659300406437592878519709040194561 := rfl
  have hBridge19 : (q11EdgeS001G017082E0LogP1 * (q11EdgeS001G017082E0LogY ^ 2)) = q11EdgeS001G017082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E0LogY ^ 2) 1 q11EdgeS001G017082E0LogP1 q11EdgeS001G017082E0LogP2 q11EdgeS001G017082E0LogP1_exact hBridge19
theorem q11EdgeS001G017082E0LogP3_exact : (q11EdgeS001G017082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082E0LogP3 := by
  have hBridge1 : q11EdgeS001G017082E0LogP3 = N3.frac (12707670014913731402140433427709616912703951312153201831218428890625) (720136903850909883766636169684061722670353941594231645984222446917373441) := rfl
  have hBridge2 : q11EdgeS001G017082E0LogP2 = N3.frac (544557761725789742567449154609141759588250625) (803421367925991659300406437592878519709040194561) := rfl
  have hBridge3 : q11EdgeS001G017082E0LogY = N3.frac (-152760470785) (946751156991) := rfl
  have hInt4 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152760470785 : Int) * (-152760470785 : Int) * (896337753263797128174081 : Int) = (23335761434454838516225 : Int) * 946751156991 * 946751156991 := rfl
  have hBridge8 : (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) = N3.frac (23335761434454838516225) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E0LogY ^ 2) = (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) := pow_two q11EdgeS001G017082E0LogY
  have hBridge10 : (q11EdgeS001G017082E0LogY ^ 2) = N3.frac (23335761434454838516225) (896337753263797128174081) := hBridge9.trans hBridge8
  have hInt11 : (803421367925991659300406437592878519709040194561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (720136903850909883766636169684061722670353941594231645984222446917373441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (544557761725789742567449154609141759588250625 : Int) * (23335761434454838516225 : Int) * (720136903850909883766636169684061722670353941594231645984222446917373441 : Int) = (12707670014913731402140433427709616912703951312153201831218428890625 : Int) * 803421367925991659300406437592878519709040194561 * 896337753263797128174081 := rfl
  have hBridge15 : (q11EdgeS001G017082E0LogP2 * (q11EdgeS001G017082E0LogY ^ 2)) = N3.frac (12707670014913731402140433427709616912703951312153201831218428890625) (720136903850909883766636169684061722670353941594231645984222446917373441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (720136903850909883766636169684061722670353941594231645984222446917373441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (720136903850909883766636169684061722670353941594231645984222446917373441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12707670014913731402140433427709616912703951312153201831218428890625 : Int) * 720136903850909883766636169684061722670353941594231645984222446917373441 = (12707670014913731402140433427709616912703951312153201831218428890625 : Int) * 720136903850909883766636169684061722670353941594231645984222446917373441 := rfl
  have hBridge19 : (q11EdgeS001G017082E0LogP2 * (q11EdgeS001G017082E0LogY ^ 2)) = q11EdgeS001G017082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E0LogY ^ 2) 2 q11EdgeS001G017082E0LogP2 q11EdgeS001G017082E0LogP3 q11EdgeS001G017082E0LogP2_exact hBridge19
theorem q11EdgeS001G017082E0LogP4_exact : (q11EdgeS001G017082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082E0LogP4 := by
  have hBridge1 : q11EdgeS001G017082E0LogP4 = N3.frac (296543155855801995865363756646718248831728844646295813360079594266712622236737547812890625) (645485894440071659348922160586861291671210152593209840603205355606096340742333067821100733982721) := rfl
  have hBridge2 : q11EdgeS001G017082E0LogP3 = N3.frac (12707670014913731402140433427709616912703951312153201831218428890625) (720136903850909883766636169684061722670353941594231645984222446917373441) := rfl
  have hBridge3 : q11EdgeS001G017082E0LogY = N3.frac (-152760470785) (946751156991) := rfl
  have hInt4 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152760470785 : Int) * (-152760470785 : Int) * (896337753263797128174081 : Int) = (23335761434454838516225 : Int) * 946751156991 * 946751156991 := rfl
  have hBridge8 : (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) = N3.frac (23335761434454838516225) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E0LogY ^ 2) = (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) := pow_two q11EdgeS001G017082E0LogY
  have hBridge10 : (q11EdgeS001G017082E0LogY ^ 2) = N3.frac (23335761434454838516225) (896337753263797128174081) := hBridge9.trans hBridge8
  have hInt11 : (720136903850909883766636169684061722670353941594231645984222446917373441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (645485894440071659348922160586861291671210152593209840603205355606096340742333067821100733982721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12707670014913731402140433427709616912703951312153201831218428890625 : Int) * (23335761434454838516225 : Int) * (645485894440071659348922160586861291671210152593209840603205355606096340742333067821100733982721 : Int) = (296543155855801995865363756646718248831728844646295813360079594266712622236737547812890625 : Int) * 720136903850909883766636169684061722670353941594231645984222446917373441 * 896337753263797128174081 := rfl
  have hBridge15 : (q11EdgeS001G017082E0LogP3 * (q11EdgeS001G017082E0LogY ^ 2)) = N3.frac (296543155855801995865363756646718248831728844646295813360079594266712622236737547812890625) (645485894440071659348922160586861291671210152593209840603205355606096340742333067821100733982721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (645485894440071659348922160586861291671210152593209840603205355606096340742333067821100733982721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (645485894440071659348922160586861291671210152593209840603205355606096340742333067821100733982721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296543155855801995865363756646718248831728844646295813360079594266712622236737547812890625 : Int) * 645485894440071659348922160586861291671210152593209840603205355606096340742333067821100733982721 = (296543155855801995865363756646718248831728844646295813360079594266712622236737547812890625 : Int) * 645485894440071659348922160586861291671210152593209840603205355606096340742333067821100733982721 := rfl
  have hBridge19 : (q11EdgeS001G017082E0LogP3 * (q11EdgeS001G017082E0LogY ^ 2)) = q11EdgeS001G017082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E0LogY ^ 2) 3 q11EdgeS001G017082E0LogP3 q11EdgeS001G017082E0LogP4 q11EdgeS001G017082E0LogP3_exact hBridge19
theorem q11EdgeS001G017082E0LogP5_exact : (q11EdgeS001G017082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082E0LogP5 := by
  have hBridge1 : q11EdgeS001G017082E0LogP5 = N3.frac (6920060340071354729261314908594644509694558838256661099764262073750648054257242472238420741867116415803212890625) (578573376385886349529963234232794541888738644880541790637711695867576269827658679476763746288124556168611838297734054401) := rfl
  have hBridge2 : q11EdgeS001G017082E0LogP4 = N3.frac (296543155855801995865363756646718248831728844646295813360079594266712622236737547812890625) (645485894440071659348922160586861291671210152593209840603205355606096340742333067821100733982721) := rfl
  have hBridge3 : q11EdgeS001G017082E0LogY = N3.frac (-152760470785) (946751156991) := rfl
  have hInt4 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152760470785 : Int) * (-152760470785 : Int) * (896337753263797128174081 : Int) = (23335761434454838516225 : Int) * 946751156991 * 946751156991 := rfl
  have hBridge8 : (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) = N3.frac (23335761434454838516225) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E0LogY ^ 2) = (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) := pow_two q11EdgeS001G017082E0LogY
  have hBridge10 : (q11EdgeS001G017082E0LogY ^ 2) = N3.frac (23335761434454838516225) (896337753263797128174081) := hBridge9.trans hBridge8
  have hInt11 : (645485894440071659348922160586861291671210152593209840603205355606096340742333067821100733982721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (578573376385886349529963234232794541888738644880541790637711695867576269827658679476763746288124556168611838297734054401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (296543155855801995865363756646718248831728844646295813360079594266712622236737547812890625 : Int) * (23335761434454838516225 : Int) * (578573376385886349529963234232794541888738644880541790637711695867576269827658679476763746288124556168611838297734054401 : Int) = (6920060340071354729261314908594644509694558838256661099764262073750648054257242472238420741867116415803212890625 : Int) * 645485894440071659348922160586861291671210152593209840603205355606096340742333067821100733982721 * 896337753263797128174081 := rfl
  have hBridge15 : (q11EdgeS001G017082E0LogP4 * (q11EdgeS001G017082E0LogY ^ 2)) = N3.frac (6920060340071354729261314908594644509694558838256661099764262073750648054257242472238420741867116415803212890625) (578573376385886349529963234232794541888738644880541790637711695867576269827658679476763746288124556168611838297734054401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (578573376385886349529963234232794541888738644880541790637711695867576269827658679476763746288124556168611838297734054401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (578573376385886349529963234232794541888738644880541790637711695867576269827658679476763746288124556168611838297734054401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6920060340071354729261314908594644509694558838256661099764262073750648054257242472238420741867116415803212890625 : Int) * 578573376385886349529963234232794541888738644880541790637711695867576269827658679476763746288124556168611838297734054401 = (6920060340071354729261314908594644509694558838256661099764262073750648054257242472238420741867116415803212890625 : Int) * 578573376385886349529963234232794541888738644880541790637711695867576269827658679476763746288124556168611838297734054401 := rfl
  have hBridge19 : (q11EdgeS001G017082E0LogP4 * (q11EdgeS001G017082E0LogY ^ 2)) = q11EdgeS001G017082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E0LogY ^ 2) 4 q11EdgeS001G017082E0LogP4 q11EdgeS001G017082E0LogP5 q11EdgeS001G017082E0LogP4_exact hBridge19
theorem q11EdgeS001G017082E0LogP6_exact : (q11EdgeS001G017082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082E0LogP6 := by
  have hBridge1 : q11EdgeS001G017082E0LogP6 = N3.frac (161484877207937554476495227647794993551587784866204451655435512892438690255950084680478701861661298453357026473021808649009668212890625) (518597160287974626579638322219875671335944386299293838751435278029417928571324856042962591297871124847618252410127784865502870834487402252180481) := rfl
  have hBridge2 : q11EdgeS001G017082E0LogP5 = N3.frac (6920060340071354729261314908594644509694558838256661099764262073750648054257242472238420741867116415803212890625) (578573376385886349529963234232794541888738644880541790637711695867576269827658679476763746288124556168611838297734054401) := rfl
  have hBridge3 : q11EdgeS001G017082E0LogY = N3.frac (-152760470785) (946751156991) := rfl
  have hInt4 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152760470785 : Int) * (-152760470785 : Int) * (896337753263797128174081 : Int) = (23335761434454838516225 : Int) * 946751156991 * 946751156991 := rfl
  have hBridge8 : (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) = N3.frac (23335761434454838516225) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E0LogY ^ 2) = (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) := pow_two q11EdgeS001G017082E0LogY
  have hBridge10 : (q11EdgeS001G017082E0LogY ^ 2) = N3.frac (23335761434454838516225) (896337753263797128174081) := hBridge9.trans hBridge8
  have hInt11 : (578573376385886349529963234232794541888738644880541790637711695867576269827658679476763746288124556168611838297734054401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (518597160287974626579638322219875671335944386299293838751435278029417928571324856042962591297871124847618252410127784865502870834487402252180481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6920060340071354729261314908594644509694558838256661099764262073750648054257242472238420741867116415803212890625 : Int) * (23335761434454838516225 : Int) * (518597160287974626579638322219875671335944386299293838751435278029417928571324856042962591297871124847618252410127784865502870834487402252180481 : Int) = (161484877207937554476495227647794993551587784866204451655435512892438690255950084680478701861661298453357026473021808649009668212890625 : Int) * 578573376385886349529963234232794541888738644880541790637711695867576269827658679476763746288124556168611838297734054401 * 896337753263797128174081 := rfl
  have hBridge15 : (q11EdgeS001G017082E0LogP5 * (q11EdgeS001G017082E0LogY ^ 2)) = N3.frac (161484877207937554476495227647794993551587784866204451655435512892438690255950084680478701861661298453357026473021808649009668212890625) (518597160287974626579638322219875671335944386299293838751435278029417928571324856042962591297871124847618252410127784865502870834487402252180481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (518597160287974626579638322219875671335944386299293838751435278029417928571324856042962591297871124847618252410127784865502870834487402252180481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (518597160287974626579638322219875671335944386299293838751435278029417928571324856042962591297871124847618252410127784865502870834487402252180481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (161484877207937554476495227647794993551587784866204451655435512892438690255950084680478701861661298453357026473021808649009668212890625 : Int) * 518597160287974626579638322219875671335944386299293838751435278029417928571324856042962591297871124847618252410127784865502870834487402252180481 = (161484877207937554476495227647794993551587784866204451655435512892438690255950084680478701861661298453357026473021808649009668212890625 : Int) * 518597160287974626579638322219875671335944386299293838751435278029417928571324856042962591297871124847618252410127784865502870834487402252180481 := rfl
  have hBridge19 : (q11EdgeS001G017082E0LogP5 * (q11EdgeS001G017082E0LogY ^ 2)) = q11EdgeS001G017082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E0LogY ^ 2) 5 q11EdgeS001G017082E0LogP5 q11EdgeS001G017082E0LogP6 q11EdgeS001G017082E0LogP5_exact hBridge19
def q11EdgeS001G017082E0LogPositive : QI := ⟨((241053065465 : Rat) / 137438953472), ((1928424523949 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082E0LogPositive_exact : logPos q11EdgeS001G017082E0LogArgument q11EdgeS001G017082E0LogK = q11EdgeS001G017082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082E0LogArgument q11EdgeS001G017082E0LogK q11EdgeS001G017082E0LogDown q11EdgeS001G017082E0LogUp q11EdgeS001G017082E0LogY q11EdgeS001G017082E0LogH0 q11EdgeS001G017082E0LogP6 q11EdgeS001G017082E0LogPositive
    q11EdgeS001G017082E0LogDown_exact q11EdgeS001G017082E0LogUp_exact q11EdgeS001G017082E0LogY_exact q11EdgeS001G017082E0LogH0_exact q11EdgeS001G017082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082E0LogDown = N3.frac (396995343103) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G017082E0LogUp = N3.frac (793990686207) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G017082E0LogY = N3.frac (-152760470785) (946751156991) := rfl
  have hBridge7 : q11EdgeS001G017082E0LogH0 = N3.frac (44942918372168351567852932906938132510922109910864411267171821345151461513754655675711974201047368626657390207544466730652) (44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877) := rfl
  have hBridge8 : q11EdgeS001G017082E0LogP6 = N3.frac (161484877207937554476495227647794993551587784866204451655435512892438690255950084680478701861661298453357026473021808649009668212890625) (518597160287974626579638322219875671335944386299293838751435278029417928571324856042962591297871124847618252410127784865502870834487402252180481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (396995343103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396995343102 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (946751156991 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946751156990 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-152760470785 : Int) * 1 < (0 : Int) * 946751156991 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152760470784 rfl
  have hBridge16 : q11EdgeS001G017082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G017082E0LogY) = N3.frac (152760470785) (946751156991) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-152760470785) (946751156991))
  have hInt18 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42177906039309595901540511319432473949163190735438514283726893863007682117634933140479736353995703900103675046980452235208142580989107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-152760470785 : Int) * (44942918372168351567852932906938132510922109910864411267171821345151461513754655675711974201047368626657390207544466730652 : Int) * (42177906039309595901540511319432473949163190735438514283726893863007682117634933140479736353995703900103675046980452235208142580989107 : Int) = (-6865501368984263226782606902506887715237175664449161851475025844171249237971969954007333469013770271493621829003941596596169310001820 : Int) * 946751156991 * 44550149981713248913807169035925179725432875655801717879103800581803372776729718319710808464185590824983111548925522188877 := rfl
  have hBridge22 : (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogH0) = N3.frac (-6865501368984263226782606902506887715237175664449161851475025844171249237971969954007333469013770271493621829003941596596169310001820) (42177906039309595901540511319432473949163190735438514283726893863007682117634933140479736353995703900103675046980452235208142580989107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42177906039309595901540511319432473949163190735438514283726893863007682117634933140479736353995703900103675046980452235208142580989107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42177906039309595901540511319432473949163190735438514283726893863007682117634933140479736353995703900103675046980452235208142580989107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6865501368984263226782606902506887715237175664449161851475025844171249237971969954007333469013770271493621829003941596596169310001820 : Int) * (42177906039309595901540511319432473949163190735438514283726893863007682117634933140479736353995703900103675046980452235208142580989107 : Int) = (-13731002737968526453565213805013775430474351328898323702950051688342498475943939908014666938027540542987243658007883193192338620003640 : Int) * 1 * 42177906039309595901540511319432473949163190735438514283726893863007682117634933140479736353995703900103675046980452235208142580989107 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogH0)) = N3.frac (-13731002737968526453565213805013775430474351328898323702950051688342498475943939908014666938027540542987243658007883193192338620003640) (42177906039309595901540511319432473949163190735438514283726893863007682117634933140479736353995703900103675046980452235208142580989107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (518597160287974626579638322219875671335944386299293838751435278029417928571324856042962591297871124847618252410127784865502870834487402252180481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490982461514887056458323762563989355333478202374487890644199140336205186409180403124391351314590955764693189039977954567570782285582977746665889539296892671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152760470785 : Int) * (161484877207937554476495227647794993551587784866204451655435512892438690255950084680478701861661298453357026473021808649009668212890625 : Int) * (490982461514887056458323762563989355333478202374487890644199140336205186409180403124391351314590955764693189039977954567570782285582977746665889539296892671 : Int) = (24668505866942457160710995192282911382106589200416690270947101553656871390247727083250542795553035893949211727706519590794901740217821480712890625 : Int) * 946751156991 * 518597160287974626579638322219875671335944386299293838751435278029417928571324856042962591297871124847618252410127784865502870834487402252180481 := rfl
  have hBridge32 : ((-q11EdgeS001G017082E0LogY) * q11EdgeS001G017082E0LogP6) = N3.frac (24668505866942457160710995192282911382106589200416690270947101553656871390247727083250542795553035893949211727706519590794901740217821480712890625) (490982461514887056458323762563989355333478202374487890644199140336205186409180403124391351314590955764693189039977954567570782285582977746665889539296892671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (946751156991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-152760470785 : Int) * (-152760470785 : Int) * (896337753263797128174081 : Int) = (23335761434454838516225 : Int) * 946751156991 * 946751156991 := rfl
  have hBridge37 : (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) = N3.frac (23335761434454838516225) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G017082E0LogY ^ 2) = (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogY) := pow_two q11EdgeS001G017082E0LogY
  have hBridge39 : (q11EdgeS001G017082E0LogY ^ 2) = N3.frac (23335761434454838516225) (896337753263797128174081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 896337753263797128174081 - (23335761434454838516225 : Int) * 1) * (896337753263797128174081 : Int) = (873001991829342289657856 : Int) * 1 * 896337753263797128174081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G017082E0LogY ^ 2)) = N3.frac (873001991829342289657856) (896337753263797128174081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (490982461514887056458323762563989355333478202374487890644199140336205186409180403124391351314590955764693189039977954567570782285582977746665889539296892671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (896337753263797128174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (478199947837767826689158949987886578609967156317389831807121923401679020738086699272171389304670129769347041948095588637644971679538037733935048431234973696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (873001991829342289657856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (24668505866942457160710995192282911382106589200416690270947101553656871390247727083250542795553035893949211727706519590794901740217821480712890625 : Int) * 896337753263797128174081 * (478199947837767826689158949987886578609967156317389831807121923401679020738086699272171389304670129769347041948095588637644971679538037733935048431234973696 : Int) = (24668505866942457160710995192282911382106589200416690270947101553656871390247727083250542795553035893949211727706519590794901740217821480712890625 : Int) * 490982461514887056458323762563989355333478202374487890644199140336205186409180403124391351314590955764693189039977954567570782285582977746665889539296892671 * (873001991829342289657856 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G017082E0LogY) * q11EdgeS001G017082E0LogP6) / ((1 : Rat) - (q11EdgeS001G017082E0LogY ^ 2))) = N3.frac (24668505866942457160710995192282911382106589200416690270947101553656871390247727083250542795553035893949211727706519590794901740217821480712890625) (478199947837767826689158949987886578609967156317389831807121923401679020738086699272171389304670129769347041948095588637644971679538037733935048431234973696) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (478199947837767826689158949987886578609967156317389831807121923401679020738086699272171389304670129769347041948095588637644971679538037733935048431234973696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (239099973918883913344579474993943289304983578158694915903560961700839510369043349636085694652335064884673520974047794318822485839769018866967524215617486848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (24668505866942457160710995192282911382106589200416690270947101553656871390247727083250542795553035893949211727706519590794901740217821480712890625 : Int) * (239099973918883913344579474993943289304983578158694915903560961700839510369043349636085694652335064884673520974047794318822485839769018866967524215617486848 : Int) = (24668505866942457160710995192282911382106589200416690270947101553656871390247727083250542795553035893949211727706519590794901740217821480712890625 : Int) * 1 * 478199947837767826689158949987886578609967156317389831807121923401679020738086699272171389304670129769347041948095588637644971679538037733935048431234973696 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G017082E0LogY) * q11EdgeS001G017082E0LogP6) / ((1 : Rat) - (q11EdgeS001G017082E0LogY ^ 2)))) = N3.frac (24668505866942457160710995192282911382106589200416690270947101553656871390247727083250542795553035893949211727706519590794901740217821480712890625) (239099973918883913344579474993943289304983578158694915903560961700839510369043349636085694652335064884673520974047794318822485839769018866967524215617486848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G017082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G017082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G017082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G017082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((793990686207 : Int) * 549755813888 - (396995343103 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G017082E0LogUp - q11EdgeS001G017082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793990686206 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (396995343103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (793990686206 : Int) = (1 : Int) * 1099511627776 * (396995343103 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G017082E0LogUp - q11EdgeS001G017082E0LogDown) / q11EdgeS001G017082E0LogDown) = N3.frac (1) (793990686206) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (42177906039309595901540511319432473949163190735438514283726893863007682117634933140479736353995703900103675046980452235208142580989107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (239099973918883913344579474993943289304983578158694915903560961700839510369043349636085694652335064884673520974047794318822485839769018866967524215617486848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18410697991754061327532619574533633276483735518219508524574194050964642298416337921978598488229799996119861115001680162549331409662214452756499364602546487296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13731002737968526453565213805013775430474351328898323702950051688342498475943939908014666938027540542987243658007883193192338620003640 : Int) * 239099973918883913344579474993943289304983578158694915903560961700839510369043349636085694652335064884673520974047794318822485839769018866967524215617486848 - (24668505866942457160710995192282911382106589200416690270947101553656871390247727083250542795553035893949211727706519590794901740217821480712890625 : Int) * 42177906039309595901540511319432473949163190735438514283726893863007682117634933140479736353995703900103675046980452235208142580989107) * (18410697991754061327532619574533633276483735518219508524574194050964642298416337921978598488229799996119861115001680162549331409662214452756499364602546487296 : Int) = (-5993596371929813021406423289506527279651840311179424151295460247546526928241437421841956150651204976729765340427786495999780234780491174779221804581429876045 : Int) * 42177906039309595901540511319432473949163190735438514283726893863007682117634933140479736353995703900103675046980452235208142580989107 * 239099973918883913344579474993943289304983578158694915903560961700839510369043349636085694652335064884673520974047794318822485839769018866967524215617486848 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082E0LogY) * q11EdgeS001G017082E0LogP6) / ((1 : Rat) - (q11EdgeS001G017082E0LogY ^ 2))))) = N3.frac (-5993596371929813021406423289506527279651840311179424151295460247546526928241437421841956150651204976729765340427786495999780234780491174779221804581429876045) (18410697991754061327532619574533633276483735518219508524574194050964642298416337921978598488229799996119861115001680162549331409662214452756499364602546487296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G017082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18410697991754061327532619574533633276483735518219508524574194050964642298416337921978598488229799996119861115001680162549331409662214452756499364602546487296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8778904910923987067953405177370850218049876937017206442153069520456620358665627442349719280352497098979883725643959122919717507201297022226571733762048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5993596371929813021406423289506527279651840311179424151295460247546526928241437421841956150651204976729765340427786495999780234780491174779221804581429876045 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 18410697991754061327532619574533633276483735518219508524574194050964642298416337921978598488229799996119861115001680162549331409662214452756499364602546487296) * (8778904910923987067953405177370850218049876937017206442153069520456620358665627442349719280352497098979883725643959122919717507201297022226571733762048000000000000000000000 : Int) = (15397250100824886091947296482386958708316375253296531246490705632784522078728181726998332832901980212748167064389947651946687247742912112140830442792488563170335314753177423 : Int) * 18410697991754061327532619574533633276483735518219508524574194050964642298416337921978598488229799996119861115001680162549331409662214452756499364602546487296 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082E0LogY) * q11EdgeS001G017082E0LogP6) / ((1 : Rat) - (q11EdgeS001G017082E0LogY ^ 2))))) + ((q11EdgeS001G017082E0LogK : Rat) * L2.lo)) = N3.frac (15397250100824886091947296482386958708316375253296531246490705632784522078728181726998332832901980212748167064389947651946687247742912112140830442792488563170335314753177423) (8778904910923987067953405177370850218049876937017206442153069520456620358665627442349719280352497098979883725643959122919717507201297022226571733762048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (42177906039309595901540511319432473949163190735438514283726893863007682117634933140479736353995703900103675046980452235208142580989107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (239099973918883913344579474993943289304983578158694915903560961700839510369043349636085694652335064884673520974047794318822485839769018866967524215617486848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6136899330584687109177539858177877758827911839406502841524731350321547432805445973992866162743266665373287038333893387516443803220738150918833121534182162432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13731002737968526453565213805013775430474351328898323702950051688342498475943939908014666938027540542987243658007883193192338620003640 : Int) * 239099973918883913344579474993943289304983578158694915903560961700839510369043349636085694652335064884673520974047794318822485839769018866967524215617486848 + (24668505866942457160710995192282911382106589200416690270947101553656871390247727083250542795553035893949211727706519590794901740217821480712890625 : Int) * 42177906039309595901540511319432473949163190735438514283726893863007682117634933140479736353995703900103675046980452235208142580989107) * (6136899330584687109177539858177877758827911839406502841524731350321547432805445973992866162743266665373287038333893387516443803220738150918833121534182162432 : Int) = (-1997865456043621039299094962252344673346757319445003138143763315273557762992759742581268726610207128738199270919869296644325405932692102261892432183881573265 : Int) * 42177906039309595901540511319432473949163190735438514283726893863007682117634933140479736353995703900103675046980452235208142580989107 * 239099973918883913344579474993943289304983578158694915903560961700839510369043349636085694652335064884673520974047794318822485839769018866967524215617486848 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082E0LogY) * q11EdgeS001G017082E0LogP6) / ((1 : Rat) - (q11EdgeS001G017082E0LogY ^ 2))))) = N3.frac (-1997865456043621039299094962252344673346757319445003138143763315273557762992759742581268726610207128738199270919869296644325405932692102261892432183881573265) (6136899330584687109177539858177877758827911839406502841524731350321547432805445973992866162743266665373287038333893387516443803220738150918833121534182162432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6136899330584687109177539858177877758827911839406502841524731350321547432805445973992866162743266665373287038333893387516443803220738150918833121534182162432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793990686206 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6136899330584687109177539858177877758827911839406502841524731350321547432805445973992866162743266665373287038333893387516443803220738150918833121534182162432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1997865456043621039299094962252344673346757319445003138143763315273557762992759742581268726610207128738199270919869296644325405932692102261892432183881573265 : Int) * 793990686206 + (1 : Int) * 6136899330584687109177539858177877758827911839406502841524731350321547432805445973992866162743266665373287038333893387516443803220738150918833121534182162432) * (6136899330584687109177539858177877758827911839406502841524731350321547432805445973992866162743266665373287038333893387516443803220738150918833121534182162432 : Int) = (-1997865456035891856278184216446858075708951227289609948990665988038680499029569082361876467934772161638845080960383646069981200880894381850660293692265800593 : Int) * 6136899330584687109177539858177877758827911839406502841524731350321547432805445973992866162743266665373287038333893387516443803220738150918833121534182162432 * 793990686206 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082E0LogY) * q11EdgeS001G017082E0LogP6) / ((1 : Rat) - (q11EdgeS001G017082E0LogY ^ 2))))) + ((q11EdgeS001G017082E0LogUp - q11EdgeS001G017082E0LogDown) / q11EdgeS001G017082E0LogDown)) = N3.frac (-1997865456035891856278184216446858075708951227289609948990665988038680499029569082361876467934772161638845080960383646069981200880894381850660293692265800593) (6136899330584687109177539858177877758827911839406502841524731350321547432805445973992866162743266665373287038333893387516443803220738150918833121534182162432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G017082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6136899330584687109177539858177877758827911839406502841524731350321547432805445973992866162743266665373287038333893387516443803220738150918833121534182162432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2926301636974662355984468392456950072683292312339068814051023173485540119555209147449906426784165699659961241881319707639905835733765674075523911254016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1997865456035891856278184216446858075708951227289609948990665988038680499029569082361876467934772161638845080960383646069981200880894381850660293692265800593 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 6136899330584687109177539858177877758827911839406502841524731350321547432805445973992866162743266665373287038333893387516443803220738150918833121534182162432) * (2926301636974662355984468392456950072683292312339068814051023173485540119555209147449906426784165699659961241881319707639905835733765674075523911254016000000000000000000000 : Int) = (5132416700882474417706578484657921865077128010310414997862718866537486712642576936411417066403737245035872451214922659548679235849596133472960116465373371895800359105914939 : Int) * 6136899330584687109177539858177877758827911839406502841524731350321547432805445973992866162743266665373287038333893387516443803220738150918833121534182162432 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082E0LogY) * q11EdgeS001G017082E0LogP6) / ((1 : Rat) - (q11EdgeS001G017082E0LogY ^ 2))))) + ((q11EdgeS001G017082E0LogUp - q11EdgeS001G017082E0LogDown) / q11EdgeS001G017082E0LogDown)) + ((q11EdgeS001G017082E0LogK : Rat) * L2.hi)) = N3.frac (5132416700882474417706578484657921865077128010310414997862718866537486712642576936411417066403737245035872451214922659548679235849596133472960116465373371895800359105914939) (2926301636974662355984468392456950072683292312339068814051023173485540119555209147449906426784165699659961241881319707639905835733765674075523911254016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8778904910923987067953405177370850218049876937017206442153069520456620358665627442349719280352497098979883725643959122919717507201297022226571733762048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1928424523720 : Int) * 8778904910923987067953405177370850218049876937017206442153069520456620358665627442349719280352497098979883725643959122919717507201297022226571733762048000000000000000000000 ≤ (15397250100824886091947296482386958708316375253296531246490705632784522078728181726998332832901980212748167064389947651946687247742912112140830442792488563170335314753177423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 391840645270506628199929740744063676094610189493216635155070160016139248456618652816301759515983841851725291726021314983798132939882698691888865500225080003416030862901248 rfl
  have hInt115 : (15397250100824886091947296482386958708316375253296531246490705632784522078728181726998332832901980212748167064389947651946687247742912112140830442792488563170335314753177423 : Int) * 1099511627776 < ((1928424523720 : Int)+1) * 8778904910923987067953405177370850218049876937017206442153069520456620358665627442349719280352497098979883725643959122919717507201297022226571733762048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8387064265653480439753475436626786541955266747523989806997999360440481110209008789533417520836513257128158433917937807935919374261414323534682868261822919996583969137098751 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082E0LogY) * q11EdgeS001G017082E0LogP6) / ((1 : Rat) - (q11EdgeS001G017082E0LogY ^ 2))))) + ((q11EdgeS001G017082E0LogK : Rat) * L2.lo))) = N3.frac (1928424523720) 1099511627776 := root129_rdn_cert (1928424523720 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2926301636974662355984468392456950072683292312339068814051023173485540119555209147449906426784165699659961241881319707639905835733765674075523911254016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1928424523949 : Int)-1) * 2926301636974662355984468392456950072683292312339068814051023173485540119555209147449906426784165699659961241881319707639905835733765674075523911254016000000000000000000000 < (5132416700882474417706578484657921865077128010310414997862718866537486712642576936411417066403737245035872451214922659548679235849596133472960116465373371895800359105914939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900773905853297804084334406092890007731601248164285220528791426701720162371683463999364788078790996519925102839426237447101728574614177252411169582095898869878569685745663 rfl
  have hInt119 : (5132416700882474417706578484657921865077128010310414997862718866537486712642576936411417066403737245035872451214922659548679235849596133472960116465373371895800359105914939 : Int) * 1099511627776 ≤ (1928424523949 : Int) * 2926301636974662355984468392456950072683292312339068814051023173485540119555209147449906426784165699659961241881319707639905835733765674075523911254016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2025527731121364551900133986364060064951691064174783593522231746783819957183525683450541638705374703140036139041893470192804107159151496823112741671920101130121430314254336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082E0LogY) * q11EdgeS001G017082E0LogP6) / ((1 : Rat) - (q11EdgeS001G017082E0LogY ^ 2))))) + ((q11EdgeS001G017082E0LogUp - q11EdgeS001G017082E0LogDown) / q11EdgeS001G017082E0LogDown)) + ((q11EdgeS001G017082E0LogK : Rat) * L2.hi))) = N3.frac (1928424523949) 1099511627776 := root129_rup_cert (1928424523949 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G017082E0LogPositive.lo = N3.frac (241053065465) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G017082E0LogPositive.hi = N3.frac (1928424523949) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1928424523720 : Int) * 137438953472 = (241053065465 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082E0LogY) * q11EdgeS001G017082E0LogP6) / ((1 : Rat) - (q11EdgeS001G017082E0LogY ^ 2))))) + ((q11EdgeS001G017082E0LogK : Rat) * L2.lo))) = q11EdgeS001G017082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1928424523949 : Int) * 1099511627776 = (1928424523949 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G017082E0LogY * q11EdgeS001G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082E0LogY) * q11EdgeS001G017082E0LogP6) / ((1 : Rat) - (q11EdgeS001G017082E0LogY ^ 2))))) + ((q11EdgeS001G017082E0LogUp - q11EdgeS001G017082E0LogDown) / q11EdgeS001G017082E0LogDown)) + ((q11EdgeS001G017082E0LogK : Rat) * L2.hi))) = q11EdgeS001G017082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G017082E0LogValue : QI := ⟨((241053065465 : Rat) / 137438953472), ((1928424523949 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082E0LogValue_exact : logI q11EdgeS001G017082E0LogArgument = q11EdgeS001G017082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082E0LogArgument q11EdgeS001G017082E0LogK q11EdgeS001G017082E0LogPositive q11EdgeS001G017082E0LogValue q11EdgeS001G017082E0LogK_exact q11EdgeS001G017082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082E0LogArgument = N3.frac (9061822103013485045986578698041337813343521) (1568591884041326121709456102087488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1568591884041326121709456102087488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568591884041326121709456102087488024999999 rfl
  have hInt7 : (0 : Int) * 1568591884041326121709456102087488025000000 < (9061822103013485045986578698041337813343521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9061822103013485045986578698041337813343520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082E0LogPositive.lo = N3.frac (241053065465) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G017082E0LogPositive.hi = N3.frac (1928424523949) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G017082E0LogValue.lo = N3.frac (241053065465) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G017082E0LogValue.hi = N3.frac (1928424523949) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (241053065465 : Int) * 137438953472 = (241053065465 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G017082E0LogPositive.lo = q11EdgeS001G017082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1928424523949 : Int) * 1099511627776 = (1928424523949 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G017082E0LogPositive.hi = q11EdgeS001G017082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082E0AtanMagnitude : Rat := ((3007634355654167670289 : Rat) / 126323733725000000000)
def q11EdgeS001G017082E0AtanReduced : Rat := ((126323733725000000000 : Rat) / 3007634355654167670289)
def q11EdgeS001G017082E0AtanRatio : Rat := ((126323733725000000000 : Rat) / 3007634355654167670289)
def q11EdgeS001G017082E0AtanDown : Rat := ((11545154569 : Rat) / 274877906944)
def q11EdgeS001G017082E0AtanUp : Rat := ((46180618277 : Rat) / 1099511627776)
def q11EdgeS001G017082E0AtanIndex : Nat := 0
theorem q11EdgeS001G017082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082E0AtanArgument = q11EdgeS001G017082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082E0AtanArgument = N3.frac (3007634355654167670289) (126323733725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (0 : Int) * 126323733725000000000 ≤ (3007634355654167670289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007634355654167670289 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082E0AtanMagnitude = N3.frac (3007634355654167670289) (126323733725000000000) := rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007634355654167670289 : Int) * 126323733725000000000 = (3007634355654167670289 : Int) * 126323733725000000000 := rfl
  have hBridge11 : q11EdgeS001G017082E0AtanArgument = q11EdgeS001G017082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082E0AtanMagnitude = q11EdgeS001G017082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G017082E0AtanMagnitude = N3.frac (3007634355654167670289) (126323733725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (1 : Int) * 126323733725000000000 < (3007634355654167670289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2881310621929167670288 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007634355654167670289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007634355654167670289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 126323733725000000000 * (3007634355654167670289 : Int) = (126323733725000000000 : Int) * 1 * (3007634355654167670289 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082E0AtanMagnitude) = N3.frac (126323733725000000000) (3007634355654167670289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082E0AtanReduced = N3.frac (126323733725000000000) (3007634355654167670289) := rfl
  have hInt14 : (3007634355654167670289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007634355654167670289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (126323733725000000000 : Int) * 3007634355654167670289 = (126323733725000000000 : Int) * 3007634355654167670289 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082E0AtanMagnitude) = q11EdgeS001G017082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082E0AtanIndex_exact : atIdx q11EdgeS001G017082E0AtanReduced = q11EdgeS001G017082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G017082E0AtanReduced = N3.frac (126323733725000000000) (3007634355654167670289) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007634355654167670289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007634355654167670288 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (126323733725000000000 : Int) * 8 < (1 : Int) * 3007634355654167670289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997044485854167670288 rfl
  have hBridge13 : q11EdgeS001G017082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G017082E0AtanIndex]
theorem q11EdgeS001G017082E0AtanRatio_exact : (q11EdgeS001G017082E0AtanReduced - (q11EdgeS001G017082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082E0AtanReduced * ((q11EdgeS001G017082E0AtanIndex : Rat) / 4)) = q11EdgeS001G017082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G017082E0AtanReduced = N3.frac (126323733725000000000) (3007634355654167670289) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G017082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G017082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G017082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007634355654167670289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007634355654167670289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((126323733725000000000 : Int) * 1 - (0 : Int) * 3007634355654167670289) * (3007634355654167670289 : Int) = (126323733725000000000 : Int) * 3007634355654167670289 * 1 := rfl
  have hBridge16 : (q11EdgeS001G017082E0AtanReduced - ((q11EdgeS001G017082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (126323733725000000000) (3007634355654167670289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007634355654167670289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126323733725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007634355654167670289 * 1 := rfl
  have hBridge22 : (q11EdgeS001G017082E0AtanReduced * ((q11EdgeS001G017082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082E0AtanReduced * ((q11EdgeS001G017082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007634355654167670289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007634355654167670289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (126323733725000000000 : Int) * 1 * (3007634355654167670289 : Int) = (126323733725000000000 : Int) * 3007634355654167670289 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082E0AtanReduced - ((q11EdgeS001G017082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082E0AtanReduced * ((q11EdgeS001G017082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (126323733725000000000) (3007634355654167670289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082E0AtanRatio = N3.frac (126323733725000000000) (3007634355654167670289) := rfl
  have hInt35 : (3007634355654167670289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007634355654167670289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (126323733725000000000 : Int) * 3007634355654167670289 = (126323733725000000000 : Int) * 3007634355654167670289 := rfl
  have hBridge38 : ((q11EdgeS001G017082E0AtanReduced - ((q11EdgeS001G017082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082E0AtanReduced * ((q11EdgeS001G017082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082E0AtanDown_exact : rdn q11EdgeS001G017082E0AtanRatio = q11EdgeS001G017082E0AtanDown := by
  have hBridge1 : q11EdgeS001G017082E0AtanRatio = N3.frac (126323733725000000000) (3007634355654167670289) := rfl
  have hInt2 : 0 < (3007634355654167670289 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46180618276 : Int) * 3007634355654167670289 ≤ (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2468398495483464398236 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 < ((46180618276 : Int)+1) * 3007634355654167670289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539235860170703272052 rfl
  have hBridge5 : (rdn q11EdgeS001G017082E0AtanRatio) = N3.frac (46180618276) 1099511627776 := root129_rdn_cert (46180618276 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082E0AtanDown = N3.frac (11545154569) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46180618276 : Int) * 274877906944 = (11545154569 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082E0AtanRatio) = q11EdgeS001G017082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082E0AtanUp_exact : rup q11EdgeS001G017082E0AtanRatio = q11EdgeS001G017082E0AtanUp := by
  have hBridge1 : q11EdgeS001G017082E0AtanRatio = N3.frac (126323733725000000000) (3007634355654167670289) := rfl
  have hInt2 : 0 < (3007634355654167670289 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46180618277 : Int)-1) * 3007634355654167670289 < (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2468398495483464398235 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 ≤ (46180618277 : Int) * 3007634355654167670289 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 539235860170703272053 rfl
  have hBridge5 : (rup q11EdgeS001G017082E0AtanRatio) = N3.frac (46180618277) 1099511627776 := root129_rup_cert (46180618277 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082E0AtanUp = N3.frac (46180618277) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46180618277 : Int) * 1099511627776 = (46180618277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082E0AtanRatio) = q11EdgeS001G017082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082E0AtanH0 : Rat := ((8527984623413101411704118174237085000980306583099612489303313579170210120088796271459416616412625955737101016568904853 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G017082E0AtanH1 : Rat := ((37604630171779946620655516891232473975022295574272770042121551031490792439375580613832616099067 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G017082E0AtanH2 : Rat := ((298555732107831265672785415249652617781899138456035765368993475579721333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G017082E0AtanH3 : Rat := ((564415726848146517741945204624922692522290085535 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G017082E0AtanH4 : Rat := ((829936885638858643428647 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G017082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082E0AtanP1 : Rat := ((133290594022101575761 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G017082E0AtanP2 : Rat := ((17766382454764700323527863719119222729121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G017082E0AtanP3 : Rat := ((2368091671019430084177904310301362645165435913213100962436081 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G017082E0AtanP4 : Rat := ((315644345528970978937571889303729505499846200384765918079546495381137059341432641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G017082E0AtanP5 : Rat := ((42072422315274023407590259754355432604231050163584394743429982908655831527221042817238180281339814801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G017082E0AtanP6 : Rat := ((5607858162351596682017425687090473207351479432972303228821311963043831450081811969582438700797485548945090005410010638561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G017082E0AtanH6_exact : hsum (-q11EdgeS001G017082E0AtanDown ^ 2) 6 0 = q11EdgeS001G017082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G017082E0AtanDown = N3.frac (11545154569) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11545154569 : Int) * (11545154569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133290594022101575761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E0AtanDown ^ 2) = (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) := pow_two q11EdgeS001G017082E0AtanDown
  have hBridge8 : (q11EdgeS001G017082E0AtanDown ^ 2) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082E0AtanDown ^ 2)) = N3.frac (-133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082E0AtanH5_exact : hsum (-q11EdgeS001G017082E0AtanDown ^ 2) 5 1 = q11EdgeS001G017082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G017082E0AtanDown = N3.frac (11545154569) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11545154569 : Int) * (11545154569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133290594022101575761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E0AtanDown ^ 2) = (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) := pow_two q11EdgeS001G017082E0AtanDown
  have hBridge8 : (q11EdgeS001G017082E0AtanDown ^ 2) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082E0AtanDown ^ 2)) = N3.frac (-133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-133290594022101575761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH6)) = q11EdgeS001G017082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082E0AtanDown ^ 2) 5 0 q11EdgeS001G017082E0AtanH6 q11EdgeS001G017082E0AtanH5 q11EdgeS001G017082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_98cbac3ac5194ef0 : q11EdgeS001G017082E0AtanH4 = N3.frac (829936885638858643428647) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E0AtanH4_exact : hsum (-q11EdgeS001G017082E0AtanDown ^ 2) 4 2 = q11EdgeS001G017082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G017082E0AtanDown = N3.frac (11545154569) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11545154569 : Int) * (11545154569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133290594022101575761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E0AtanDown ^ 2) = (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) := pow_two q11EdgeS001G017082E0AtanDown
  have hBridge8 : (q11EdgeS001G017082E0AtanDown ^ 2) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082E0AtanDown ^ 2)) = N3.frac (-133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082E0AtanH4 = N3.frac (829936885638858643428647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_98cbac3ac5194ef0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-133290594022101575761 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-133290594022101575761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH5) = N3.frac (-133290594022101575761) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-133290594022101575761 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829936885638858643428647 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH5)) = N3.frac (829936885638858643428647) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829936885638858643428647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829936885638858643428647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH5)) = q11EdgeS001G017082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082E0AtanDown ^ 2) 4 1 q11EdgeS001G017082E0AtanH5 q11EdgeS001G017082E0AtanH4 q11EdgeS001G017082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eb271672ff50a117 : q11EdgeS001G017082E0AtanH3 = N3.frac (564415726848146517741945204624922692522290085535) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E0AtanH3_exact : hsum (-q11EdgeS001G017082E0AtanDown ^ 2) 3 3 = q11EdgeS001G017082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G017082E0AtanDown = N3.frac (11545154569) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11545154569 : Int) * (11545154569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133290594022101575761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E0AtanDown ^ 2) = (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) := pow_two q11EdgeS001G017082E0AtanDown
  have hBridge8 : (q11EdgeS001G017082E0AtanDown ^ 2) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082E0AtanDown ^ 2)) = N3.frac (-133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082E0AtanH3 = N3.frac (564415726848146517741945204624922692522290085535) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eb271672ff50a117
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082E0AtanH4 = N3.frac (829936885638858643428647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_98cbac3ac5194ef0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-133290594022101575761 : Int) * (829936885638858643428647 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-110622780487656451019434182439625926468225367 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH4) = N3.frac (-110622780487656451019434182439625926468225367) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-110622780487656451019434182439625926468225367 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564415726848146517741945204624922692522290085535 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH4)) = N3.frac (564415726848146517741945204624922692522290085535) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564415726848146517741945204624922692522290085535 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564415726848146517741945204624922692522290085535 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH4)) = q11EdgeS001G017082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082E0AtanDown ^ 2) 3 2 q11EdgeS001G017082E0AtanH4 q11EdgeS001G017082E0AtanH3 q11EdgeS001G017082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bb6a25d21b05d97d : q11EdgeS001G017082E0AtanH2 = N3.frac (298555732107831265672785415249652617781899138456035765368993475579721333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E0AtanH2_exact : hsum (-q11EdgeS001G017082E0AtanDown ^ 2) 2 4 = q11EdgeS001G017082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G017082E0AtanDown = N3.frac (11545154569) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11545154569 : Int) * (11545154569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133290594022101575761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E0AtanDown ^ 2) = (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) := pow_two q11EdgeS001G017082E0AtanDown
  have hBridge8 : (q11EdgeS001G017082E0AtanDown ^ 2) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082E0AtanDown ^ 2)) = N3.frac (-133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082E0AtanH2 = N3.frac (298555732107831265672785415249652617781899138456035765368993475579721333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bb6a25d21b05d97d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082E0AtanH3 = N3.frac (564415726848146517741945204624922692522290085535) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eb271672ff50a117
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-133290594022101575761 : Int) * (564415726848146517741945204624922692522290085535 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-75231307507005674096489607044209425477903780218820460296670972717135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH3) = N3.frac (-75231307507005674096489607044209425477903780218820460296670972717135) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-75231307507005674096489607044209425477903780218820460296670972717135 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298555732107831265672785415249652617781899138456035765368993475579721333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH3)) = N3.frac (298555732107831265672785415249652617781899138456035765368993475579721333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298555732107831265672785415249652617781899138456035765368993475579721333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298555732107831265672785415249652617781899138456035765368993475579721333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH3)) = q11EdgeS001G017082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082E0AtanDown ^ 2) 2 3 q11EdgeS001G017082E0AtanH3 q11EdgeS001G017082E0AtanH2 q11EdgeS001G017082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_15ce2d1caf3686fb : q11EdgeS001G017082E0AtanH1 = N3.frac (37604630171779946620655516891232473975022295574272770042121551031490792439375580613832616099067) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E0AtanH1_exact : hsum (-q11EdgeS001G017082E0AtanDown ^ 2) 1 5 = q11EdgeS001G017082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G017082E0AtanDown = N3.frac (11545154569) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11545154569 : Int) * (11545154569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133290594022101575761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E0AtanDown ^ 2) = (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) := pow_two q11EdgeS001G017082E0AtanDown
  have hBridge8 : (q11EdgeS001G017082E0AtanDown ^ 2) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082E0AtanDown ^ 2)) = N3.frac (-133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082E0AtanH1 = N3.frac (37604630171779946620655516891232473975022295574272770042121551031490792439375580613832616099067) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_15ce2d1caf3686fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082E0AtanH2 = N3.frac (298555732107831265672785415249652617781899138456035765368993475579721333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bb6a25d21b05d97d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-133290594022101575761 : Int) * (298555732107831265672785415249652617781899138456035765368993475579721333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-39794670881356253585359430572834441208840340673731869634324472578173980250881716436567409413 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH2) = N3.frac (-39794670881356253585359430572834441208840340673731869634324472578173980250881716436567409413) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-39794670881356253585359430572834441208840340673731869634324472578173980250881716436567409413 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37604630171779946620655516891232473975022295574272770042121551031490792439375580613832616099067 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH2)) = N3.frac (37604630171779946620655516891232473975022295574272770042121551031490792439375580613832616099067) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37604630171779946620655516891232473975022295574272770042121551031490792439375580613832616099067 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37604630171779946620655516891232473975022295574272770042121551031490792439375580613832616099067 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH2)) = q11EdgeS001G017082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082E0AtanDown ^ 2) 1 4 q11EdgeS001G017082E0AtanH2 q11EdgeS001G017082E0AtanH1 q11EdgeS001G017082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5918a0d6b666b647 : q11EdgeS001G017082E0AtanH0 = N3.frac (8527984623413101411704118174237085000980306583099612489303313579170210120088796271459416616412625955737101016568904853) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E0AtanH0_exact : hsum (-q11EdgeS001G017082E0AtanDown ^ 2) 0 6 = q11EdgeS001G017082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G017082E0AtanDown = N3.frac (11545154569) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11545154569 : Int) * (11545154569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133290594022101575761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E0AtanDown ^ 2) = (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) := pow_two q11EdgeS001G017082E0AtanDown
  have hBridge8 : (q11EdgeS001G017082E0AtanDown ^ 2) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082E0AtanDown ^ 2)) = N3.frac (-133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082E0AtanH0 = N3.frac (8527984623413101411704118174237085000980306583099612489303313579170210120088796271459416616412625955737101016568904853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5918a0d6b666b647
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082E0AtanH1 = N3.frac (37604630171779946620655516891232473975022295574272770042121551031490792439375580613832616099067) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_15ce2d1caf3686fb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-133290594022101575761 : Int) * (37604630171779946620655516891232473975022295574272770042121551031490792439375580613832616099067 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-5012343493577992705061447450266363682274452660560804724238711186754001051068401574985419410888587725084357581914987 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH1) = N3.frac (-5012343493577992705061447450266363682274452660560804724238711186754001051068401574985419410888587725084357581914987) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-5012343493577992705061447450266363682274452660560804724238711186754001051068401574985419410888587725084357581914987 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8527984623413101411704118174237085000980306583099612489303313579170210120088796271459416616412625955737101016568904853 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH1)) = N3.frac (8527984623413101411704118174237085000980306583099612489303313579170210120088796271459416616412625955737101016568904853) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8527984623413101411704118174237085000980306583099612489303313579170210120088796271459416616412625955737101016568904853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8527984623413101411704118174237085000980306583099612489303313579170210120088796271459416616412625955737101016568904853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082E0AtanDown ^ 2)) * q11EdgeS001G017082E0AtanH1)) = q11EdgeS001G017082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082E0AtanDown ^ 2) 0 5 q11EdgeS001G017082E0AtanH1 q11EdgeS001G017082E0AtanH0 q11EdgeS001G017082E0AtanH1_exact hBridge33
theorem q11EdgeS001G017082E0AtanP0_exact : (q11EdgeS001G017082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G017082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_456146ae4754fa5d : q11EdgeS001G017082E0AtanP1 = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E0AtanP1_exact : (q11EdgeS001G017082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G017082E0AtanP1 = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_456146ae4754fa5d
  have hBridge2 : q11EdgeS001G017082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082E0AtanDown = N3.frac (11545154569) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11545154569 : Int) * (11545154569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133290594022101575761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E0AtanDown ^ 2) = (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) := pow_two q11EdgeS001G017082E0AtanDown
  have hBridge10 : (q11EdgeS001G017082E0AtanDown ^ 2) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (133290594022101575761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133290594022101575761 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082E0AtanP0 * (q11EdgeS001G017082E0AtanDown ^ 2)) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133290594022101575761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (133290594022101575761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082E0AtanP0 * (q11EdgeS001G017082E0AtanDown ^ 2)) = q11EdgeS001G017082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E0AtanDown ^ 2) 0 q11EdgeS001G017082E0AtanP0 q11EdgeS001G017082E0AtanP1 q11EdgeS001G017082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cef366cad48dfd5e : q11EdgeS001G017082E0AtanP2 = N3.frac (17766382454764700323527863719119222729121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E0AtanP2_exact : (q11EdgeS001G017082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G017082E0AtanP2 = N3.frac (17766382454764700323527863719119222729121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cef366cad48dfd5e
  have hBridge2 : q11EdgeS001G017082E0AtanP1 = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_456146ae4754fa5d
  have hBridge3 : q11EdgeS001G017082E0AtanDown = N3.frac (11545154569) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11545154569 : Int) * (11545154569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133290594022101575761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E0AtanDown ^ 2) = (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) := pow_two q11EdgeS001G017082E0AtanDown
  have hBridge10 : (q11EdgeS001G017082E0AtanDown ^ 2) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133290594022101575761 : Int) * (133290594022101575761 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (17766382454764700323527863719119222729121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082E0AtanP1 * (q11EdgeS001G017082E0AtanDown ^ 2)) = N3.frac (17766382454764700323527863719119222729121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17766382454764700323527863719119222729121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (17766382454764700323527863719119222729121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082E0AtanP1 * (q11EdgeS001G017082E0AtanDown ^ 2)) = q11EdgeS001G017082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E0AtanDown ^ 2) 1 q11EdgeS001G017082E0AtanP1 q11EdgeS001G017082E0AtanP2 q11EdgeS001G017082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_19d333acdef7b43a : q11EdgeS001G017082E0AtanP3 = N3.frac (2368091671019430084177904310301362645165435913213100962436081) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E0AtanP3_exact : (q11EdgeS001G017082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G017082E0AtanP3 = N3.frac (2368091671019430084177904310301362645165435913213100962436081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_19d333acdef7b43a
  have hBridge2 : q11EdgeS001G017082E0AtanP2 = N3.frac (17766382454764700323527863719119222729121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cef366cad48dfd5e
  have hBridge3 : q11EdgeS001G017082E0AtanDown = N3.frac (11545154569) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11545154569 : Int) * (11545154569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133290594022101575761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E0AtanDown ^ 2) = (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) := pow_two q11EdgeS001G017082E0AtanDown
  have hBridge10 : (q11EdgeS001G017082E0AtanDown ^ 2) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17766382454764700323527863719119222729121 : Int) * (133290594022101575761 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2368091671019430084177904310301362645165435913213100962436081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082E0AtanP2 * (q11EdgeS001G017082E0AtanDown ^ 2)) = N3.frac (2368091671019430084177904310301362645165435913213100962436081) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2368091671019430084177904310301362645165435913213100962436081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2368091671019430084177904310301362645165435913213100962436081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082E0AtanP2 * (q11EdgeS001G017082E0AtanDown ^ 2)) = q11EdgeS001G017082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E0AtanDown ^ 2) 2 q11EdgeS001G017082E0AtanP2 q11EdgeS001G017082E0AtanP3 q11EdgeS001G017082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_595dea688bef9930 : q11EdgeS001G017082E0AtanP4 = N3.frac (315644345528970978937571889303729505499846200384765918079546495381137059341432641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E0AtanP4_exact : (q11EdgeS001G017082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G017082E0AtanP4 = N3.frac (315644345528970978937571889303729505499846200384765918079546495381137059341432641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_595dea688bef9930
  have hBridge2 : q11EdgeS001G017082E0AtanP3 = N3.frac (2368091671019430084177904310301362645165435913213100962436081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_19d333acdef7b43a
  have hBridge3 : q11EdgeS001G017082E0AtanDown = N3.frac (11545154569) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11545154569 : Int) * (11545154569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133290594022101575761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E0AtanDown ^ 2) = (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) := pow_two q11EdgeS001G017082E0AtanDown
  have hBridge10 : (q11EdgeS001G017082E0AtanDown ^ 2) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2368091671019430084177904310301362645165435913213100962436081 : Int) * (133290594022101575761 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (315644345528970978937571889303729505499846200384765918079546495381137059341432641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082E0AtanP3 * (q11EdgeS001G017082E0AtanDown ^ 2)) = N3.frac (315644345528970978937571889303729505499846200384765918079546495381137059341432641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (315644345528970978937571889303729505499846200384765918079546495381137059341432641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (315644345528970978937571889303729505499846200384765918079546495381137059341432641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082E0AtanP3 * (q11EdgeS001G017082E0AtanDown ^ 2)) = q11EdgeS001G017082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E0AtanDown ^ 2) 3 q11EdgeS001G017082E0AtanP3 q11EdgeS001G017082E0AtanP4 q11EdgeS001G017082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_81c0a333adc8bfa0 : q11EdgeS001G017082E0AtanP5 = N3.frac (42072422315274023407590259754355432604231050163584394743429982908655831527221042817238180281339814801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E0AtanP5_exact : (q11EdgeS001G017082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G017082E0AtanP5 = N3.frac (42072422315274023407590259754355432604231050163584394743429982908655831527221042817238180281339814801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_81c0a333adc8bfa0
  have hBridge2 : q11EdgeS001G017082E0AtanP4 = N3.frac (315644345528970978937571889303729505499846200384765918079546495381137059341432641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_595dea688bef9930
  have hBridge3 : q11EdgeS001G017082E0AtanDown = N3.frac (11545154569) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11545154569 : Int) * (11545154569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133290594022101575761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E0AtanDown ^ 2) = (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) := pow_two q11EdgeS001G017082E0AtanDown
  have hBridge10 : (q11EdgeS001G017082E0AtanDown ^ 2) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (315644345528970978937571889303729505499846200384765918079546495381137059341432641 : Int) * (133290594022101575761 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (42072422315274023407590259754355432604231050163584394743429982908655831527221042817238180281339814801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082E0AtanP4 * (q11EdgeS001G017082E0AtanDown ^ 2)) = N3.frac (42072422315274023407590259754355432604231050163584394743429982908655831527221042817238180281339814801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42072422315274023407590259754355432604231050163584394743429982908655831527221042817238180281339814801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (42072422315274023407590259754355432604231050163584394743429982908655831527221042817238180281339814801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082E0AtanP4 * (q11EdgeS001G017082E0AtanDown ^ 2)) = q11EdgeS001G017082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E0AtanDown ^ 2) 4 q11EdgeS001G017082E0AtanP4 q11EdgeS001G017082E0AtanP5 q11EdgeS001G017082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a07711f35987a17d : q11EdgeS001G017082E0AtanP6 = N3.frac (5607858162351596682017425687090473207351479432972303228821311963043831450081811969582438700797485548945090005410010638561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E0AtanP6_exact : (q11EdgeS001G017082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G017082E0AtanP6 = N3.frac (5607858162351596682017425687090473207351479432972303228821311963043831450081811969582438700797485548945090005410010638561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a07711f35987a17d
  have hBridge2 : q11EdgeS001G017082E0AtanP5 = N3.frac (42072422315274023407590259754355432604231050163584394743429982908655831527221042817238180281339814801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_81c0a333adc8bfa0
  have hBridge3 : q11EdgeS001G017082E0AtanDown = N3.frac (11545154569) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11545154569 : Int) * (11545154569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133290594022101575761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E0AtanDown ^ 2) = (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanDown) := pow_two q11EdgeS001G017082E0AtanDown
  have hBridge10 : (q11EdgeS001G017082E0AtanDown ^ 2) = N3.frac (133290594022101575761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42072422315274023407590259754355432604231050163584394743429982908655831527221042817238180281339814801 : Int) * (133290594022101575761 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (5607858162351596682017425687090473207351479432972303228821311963043831450081811969582438700797485548945090005410010638561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082E0AtanP5 * (q11EdgeS001G017082E0AtanDown ^ 2)) = N3.frac (5607858162351596682017425687090473207351479432972303228821311963043831450081811969582438700797485548945090005410010638561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5607858162351596682017425687090473207351479432972303228821311963043831450081811969582438700797485548945090005410010638561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (5607858162351596682017425687090473207351479432972303228821311963043831450081811969582438700797485548945090005410010638561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082E0AtanP5 * (q11EdgeS001G017082E0AtanDown ^ 2)) = q11EdgeS001G017082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E0AtanDown ^ 2) 5 q11EdgeS001G017082E0AtanP5 q11EdgeS001G017082E0AtanP6 q11EdgeS001G017082E0AtanP5_exact hBridge19
def q11EdgeS001G017082E0AtanSeries : QI := ⟨((7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307 : Rat) / (3465 * 2 ^ 494)), ((7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS001G017082E0AtanShifted : QI := ⟨((7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307 : Rat) / (3465 * 2 ^ 494)), ((7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS001G017082E0AtanPositive : QI := ⟨((5167821763587888995464002057647342667516222078069243440155528457021755349429148637476171836786228155103700930484182185151755782432720960260313586820743185222947808351 : Rat) / (66089630126953125 * 2 ^ 494)), ((5167821763590963332296033769533871168534501815777736471866557653929460954662066383954670068467002568185135063368500881284328328784271000171230134436747134994664676257 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS001G017082E0AtanValue : QI := ⟨((1680955334727 : Rat) / 1099511627776), ((1680955334729 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e12d768d12da0f52 : q11EdgeS001G017082E0AtanSeries.lo = N3.frac (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51014cdc8d85a9ee : q11EdgeS001G017082E0AtanSeries.hi = N3.frac (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E0AtanSeries_exact : atser q11EdgeS001G017082E0AtanRatio = q11EdgeS001G017082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082E0AtanRatio q11EdgeS001G017082E0AtanDown q11EdgeS001G017082E0AtanUp q11EdgeS001G017082E0AtanH0 q11EdgeS001G017082E0AtanP6 q11EdgeS001G017082E0AtanSeries
    q11EdgeS001G017082E0AtanDown_exact q11EdgeS001G017082E0AtanUp_exact q11EdgeS001G017082E0AtanH0_exact q11EdgeS001G017082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082E0AtanDown = N3.frac (11545154569) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G017082E0AtanUp = N3.frac (46180618277) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G017082E0AtanH0 = N3.frac (8527984623413101411704118174237085000980306583099612489303313579170210120088796271459416616412625955737101016568904853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5918a0d6b666b647
  have hBridge7 : q11EdgeS001G017082E0AtanP6 = N3.frac (5607858162351596682017425687090473207351479432972303228821311963043831450081811969582438700797485548945090005410010638561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a07711f35987a17d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11545154569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11545154569 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11545154569 : Int) * (8527984623413101411704118174237085000980306583099612489303313579170210120088796271459416616412625955737101016568904853 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (98456900639359512137796150015409219988309156026893269313009614395396694596633204959149848047050748942166183564255036566939223357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanH0) = N3.frac (98456900639359512137796150015409219988309156026893269313009614395396694596633204959149848047050748942166183564255036566939223357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11545154569 : Int) * (5607858162351596682017425687090473207351479432972303228821311963043831450081811969582438700797485548945090005410010638561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (64743589285377480217838722308930541066226017164489715872679822294709849813177926884423581188674514229114879006075619042121136735209 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanP6) = N3.frac (64743589285377480217838722308930541066226017164489715872679822294709849813177926884423581188674514229114879006075619042121136735209) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (64743589285377480217838722308930541066226017164489715872679822294709849813177926884423581188674514229114879006075619042121136735209 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4980276098875190785987594023763887774325078243422285836359986330362296139475225144955660091436501094547298385082739926317010518093 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanP6) / (13 : Rat)) = N3.frac (4980276098875190785987594023763887774325078243422285836359986330362296139475225144955660091436501094547298385082739926317010518093) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((98456900639359512137796150015409219988309156026893269313009614395396694596633204959149848047050748942166183564255036566939223357 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (4980276098875190785987594023763887774325078243422285836359986330362296139475225144955660091436501094547298385082739926317010518093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanH0) - ((q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanP6) / (13 : Rat))) = N3.frac (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((98456900639359512137796150015409219988309156026893269313009614395396694596633204959149848047050748942166183564255036566939223357 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (4980276098875190785987594023763887774325078243422285836359986330362296139475225144955660091436501094547298385082739926317010518093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (7439193081384612856676854220891437236090088733697564837394424482726418357075648210041460982187492764276896913852504046754860455263829447551522077151797 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanH0) + ((q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanP6) / (13 : Rat))) = N3.frac (7439193081384612856676854220891437236090088733697564837394424482726418357075648210041460982187492764276896913852504046754860455263829447551522077151797) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46180618277 : Int) * 274877906944 - (11545154569 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G017082E0AtanUp - q11EdgeS001G017082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((7439193081384612856676854220891437236090088733697564837394424482726418357075648210041460982187492764276896913852504046754860455263829447551522077151797 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanH0) + ((q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G017082E0AtanUp - q11EdgeS001G017082E0AtanDown)) = N3.frac (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082E0AtanSeries.lo = N3.frac (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e12d768d12da0f52
  have hBridge52 : q11EdgeS001G017082E0AtanSeries.hi = N3.frac (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_51014cdc8d85a9ee
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanH0) - ((q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanP6) / (13 : Rat))) = q11EdgeS001G017082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanH0) + ((q11EdgeS001G017082E0AtanDown * q11EdgeS001G017082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G017082E0AtanUp - q11EdgeS001G017082E0AtanDown)) = q11EdgeS001G017082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_871936e235042800 : q11EdgeS001G017082E0AtanShifted.lo = N3.frac (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c7ea74b977c4961 : q11EdgeS001G017082E0AtanShifted.hi = N3.frac (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E0AtanShifted_exact : atanS q11EdgeS001G017082E0AtanReduced = q11EdgeS001G017082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082E0AtanReduced q11EdgeS001G017082E0AtanRatio q11EdgeS001G017082E0AtanIndex q11EdgeS001G017082E0AtanSeries q11EdgeS001G017082E0AtanShifted
    q11EdgeS001G017082E0AtanIndex_exact q11EdgeS001G017082E0AtanRatio_exact q11EdgeS001G017082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082E0AtanSeries.lo = N3.frac (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e12d768d12da0f52
  have hBridge5 : q11EdgeS001G017082E0AtanSeries.hi = N3.frac (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_51014cdc8d85a9ee
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G017082E0AtanSeries.lo) = N3.frac (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G017082E0AtanSeries.hi) = N3.frac (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G017082E0AtanShifted.lo = N3.frac (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_871936e235042800
  have hBridge17 : q11EdgeS001G017082E0AtanShifted.hi = N3.frac (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2c7ea74b977c4961
  have hInt18 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G017082E0AtanSeries.lo) = q11EdgeS001G017082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G017082E0AtanSeries.hi) = q11EdgeS001G017082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G017082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6670efe5dca531de : q11EdgeS001G017082E0AtanPositive.lo = N3.frac (5167821763587888995464002057647342667516222078069243440155528457021755349429148637476171836786228155103700930484182185151755782432720960260313586820743185222947808351) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01c88f1bb0886a8f : q11EdgeS001G017082E0AtanPositive.hi = N3.frac (5167821763590963332296033769533871168534501815777736471866557653929460954662066383954670068467002568185135063368500881284328328784271000171230134436747134994664676257) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G017082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E0AtanPositive_exact : atanP q11EdgeS001G017082E0AtanMagnitude = q11EdgeS001G017082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082E0AtanMagnitude q11EdgeS001G017082E0AtanReduced q11EdgeS001G017082E0AtanShifted q11EdgeS001G017082E0AtanPositive
    q11EdgeS001G017082E0AtanReduced_exact q11EdgeS001G017082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082E0AtanMagnitude = N3.frac (3007634355654167670289) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (1 : Int) * 126323733725000000000 < (3007634355654167670289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2881310621929167670288 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082E0AtanShifted.lo = N3.frac (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_871936e235042800
  have hBridge24 : q11EdgeS001G017082E0AtanShifted.hi = N3.frac (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2c7ea74b977c4961
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (7439193081545796612176648004939655283727332619235828345540444135774441623645946778573488105664308891683181122151258743546266042882370080808683663266357 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5167821763587888995464002057647342667516222078069243440155528457021755349429148637476171836786228155103700930484182185151755782432720960260313586820743185222947808351 : Int) * 100000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082E0AtanShifted.hi) = N3.frac (5167821763587888995464002057647342667516222078069243440155528457021755349429148637476171836786228155103700930484182185151755782432720960260313586820743185222947808351) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (7439193081384612822163540855686365089196062149013822561321632255809977511100942940630748735624182509734172480197551461542082646640441758174639186767307 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5167821763590963332296033769533871168534501815777736471866557653929460954662066383954670068467002568185135063368500881284328328784271000171230134436747134994664676257 : Int) * 200000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082E0AtanShifted.lo) = N3.frac (5167821763590963332296033769533871168534501815777736471866557653929460954662066383954670068467002568185135063368500881284328328784271000171230134436747134994664676257) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082E0AtanPositive.lo = N3.frac (5167821763587888995464002057647342667516222078069243440155528457021755349429148637476171836786228155103700930484182185151755782432720960260313586820743185222947808351) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6670efe5dca531de
  have hBridge46 : q11EdgeS001G017082E0AtanPositive.hi = N3.frac (5167821763590963332296033769533871168534501815777736471866557653929460954662066383954670068467002568185135063368500881284328328784271000171230134436747134994664676257) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_01c88f1bb0886a8f
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (5167821763587888995464002057647342667516222078069243440155528457021755349429148637476171836786228155103700930484182185151755782432720960260313586820743185222947808351 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5167821763587888995464002057647342667516222078069243440155528457021755349429148637476171836786228155103700930484182185151755782432720960260313586820743185222947808351 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082E0AtanShifted.hi) = q11EdgeS001G017082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (5167821763590963332296033769533871168534501815777736471866557653929460954662066383954670068467002568185135063368500881284328328784271000171230134436747134994664676257 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5167821763590963332296033769533871168534501815777736471866557653929460954662066383954670068467002568185135063368500881284328328784271000171230134436747134994664676257 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082E0AtanShifted.lo) = q11EdgeS001G017082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082E0AtanValue_exact : atanI q11EdgeS001G017082E0AtanArgument = q11EdgeS001G017082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082E0AtanArgument q11EdgeS001G017082E0AtanMagnitude q11EdgeS001G017082E0AtanPositive q11EdgeS001G017082E0AtanValue
    q11EdgeS001G017082E0AtanMagnitude_exact q11EdgeS001G017082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082E0AtanArgument = N3.frac (3007634355654167670289) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (0 : Int) * 126323733725000000000 ≤ (3007634355654167670289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007634355654167670289 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082E0AtanPositive.lo = N3.frac (5167821763587888995464002057647342667516222078069243440155528457021755349429148637476171836786228155103700930484182185151755782432720960260313586820743185222947808351) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6670efe5dca531de
  have hBridge10 : q11EdgeS001G017082E0AtanPositive.hi = N3.frac (5167821763590963332296033769533871168534501815777736471866557653929460954662066383954670068467002568185135063368500881284328328784271000171230134436747134994664676257) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_01c88f1bb0886a8f
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1680955334727 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) ≤ (5167821763587888995464002057647342667516222078069243440155528457021755349429148637476171836786228155103700930484182185151755782432720960260313586820743185222947808351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1802022339461769195112830808226669469473039044644742189904608804331233648496964335785979709720316491250134244230988519776734133238918018650819724142414229099696357376 rfl
  have hInt13 : (5167821763587888995464002057647342667516222078069243440155528457021755349429148637476171836786228155103700930484182185151755782432720960260313586820743185222947808351 : Int) * 1099511627776 < ((1680955334727 : Int)+1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1578246012677266142930054942158743420970364881709671884385072091013114187443813124750539242503120908771365854623909589077243127926311327782397607057585770900303642623 rfl
  have hBridge14 : (rdn q11EdgeS001G017082E0AtanPositive.lo) = N3.frac (1680955334727) 1099511627776 := root129_rdn_cert (1680955334727 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1680955334729 : Int)-1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) < (5167821763590963332296033769533871168534501815777736471866557653929460954662066383954670068467002568185135063368500881284328328784271000171230134436747134994664676257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1802023081841632490678745018267284518213136594837226859868343556031540861047469374515308088915550583392973634850846744324751195243307973584317394888171266622128914431 rfl
  have hInt17 : (5167821763590963332296033769533871168534501815777736471866557653929460954662066383954670068467002568185135063368500881284328328784271000171230134436747134994664676257 : Int) * 1099511627776 ≤ (1680955334729 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1578245270297402847364140732118128372230267331517187214421337339312806974893308086021210863307886816628526464004051364529226065921921372848899936311828733377871085568 rfl
  have hBridge18 : (rup q11EdgeS001G017082E0AtanPositive.hi) = N3.frac (1680955334729) 1099511627776 := root129_rup_cert (1680955334729 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082E0AtanValue.lo = N3.frac (1680955334727) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G017082E0AtanValue.hi = N3.frac (1680955334729) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1680955334727 : Int) * 1099511627776 = (1680955334727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082E0AtanPositive.lo) = q11EdgeS001G017082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1680955334729 : Int) * 1099511627776 = (1680955334729 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082E0AtanPositive.hi) = q11EdgeS001G017082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082E0 : EV := ⟨⟨((-9710412265 : Rat) / 68719476736), ((-38841648991 : Rat) / 274877906944)⟩, ⟨((241053065465 : Rat) / 274877906944), ((1928424523949 : Rat) / 2199023255552)⟩, ⟨((1680955334727 : Rat) / 1099511627776), ((1680955334729 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G017082E0AtU_exact : edge q11EdgeS001G017082E0U q11EdgeS001G017082Y = q11EdgeS001G017082E0 := by
  refine q11Edge082_exact q11EdgeS001G017082E0U q11EdgeS001G017082Y q11EdgeS001G017082E0LogArgument q11EdgeS001G017082E0AtanArgument q11EdgeS001G017082E0LogValue q11EdgeS001G017082E0AtanValue q11EdgeS001G017082E0
    q11EdgeS001G017082E0LogArgument_exact q11EdgeS001G017082E0AtanArgument_exact q11EdgeS001G017082E0LogValue_exact q11EdgeS001G017082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082E0U = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge5 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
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
  have hInt17 : 0 < (1252434383128044805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252434383128044804999 rfl
  have hInt18 : (0 : Int) * 1252434383128044805000 ≤ (3007634355654167670289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007634355654167670289 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082E0LogValue.lo = N3.frac (241053065465) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G017082E0LogValue.hi = N3.frac (1928424523949) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (241053065465 : Int) * (274877906944 : Int) = (241053065465 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E0LogValue.lo) = N3.frac (241053065465) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1928424523949 : Int) * (2199023255552 : Int) = (1928424523949 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E0LogValue.hi) = N3.frac (1928424523949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082E0AtanValue.lo = N3.frac (1680955334727) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G017082E0AtanValue.hi = N3.frac (1680955334729) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((241053065465 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-33824841479 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E0LogValue.lo) - (1 : Rat)) = N3.frac (-33824841479) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (26482041678379749503496355840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007634355654167670289 : Int) * (-33824841479 : Int) * (26482041678379749503496355840000 : Int) = (-7825596562061271445631704855187 : Int) * 1252434383128044805000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E0LogValue.lo) - (1 : Rat))) = N3.frac (-7825596562061271445631704855187) (26482041678379749503496355840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (1680955334727 : Int) * (4303331772736709294318157824 : Int) = (663576731586474354900234375 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082E0AtanValue.lo) = N3.frac (663576731586474354900234375) (4303331772736709294318157824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (26482041678379749503496355840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344266541818936743545452625920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7825596562061271445631704855187 : Int) * 4303331772736709294318157824 + (663576731586474354900234375 : Int) * 26482041678379749503496355840000) * (344266541818936743545452625920000 : Int) = (-48646616779878580401193413117431 : Int) * 26482041678379749503496355840000 * 4303331772736709294318157824 := rfl
  have hBridge57 : ((q11EdgeS001G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082E0AtanValue.lo)) = N3.frac (-48646616779878580401193413117431) (344266541818936743545452625920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1928424523949 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-270598731603 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E0LogValue.hi) - (1 : Rat)) = N3.frac (-270598731603) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007634355654167670289 : Int) * (-270598731603 : Int) * (2754132334551493948363621007360000 : Int) = (-813862041765623962900892908443267 : Int) * 1252434383128044805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E0LogValue.hi) - (1 : Rat))) = N3.frac (-813862041765623962900892908443267) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (1680955334729 : Int) * (4303331772736709294318157824 : Int) = (663576731587263878236015625 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082E0AtanValue.hi) = N3.frac (663576731587263878236015625) (4303331772736709294318157824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (211856333427037996027970846720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-813862041765623962900892908443267 : Int) * 4303331772736709294318157824 + (663576731587263878236015625 : Int) * 2754132334551493948363621007360000) * (211856333427037996027970846720000 : Int) = (-29936379503828852371526377572559 : Int) * 2754132334551493948363621007360000 * 4303331772736709294318157824 := rfl
  have hBridge77 : ((q11EdgeS001G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082E0AtanValue.hi)) = N3.frac (-29936379503828852371526377572559) (211856333427037996027970846720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344266541818936743545452625920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-155366596240 : Int) * 344266541818936743545452625920000 ≤ (-48646616779878580401193413117431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284246799974503429604609091436544 rfl
  have hInt80 : (-48646616779878580401193413117431 : Int) * 1099511627776 < ((-155366596240 : Int)+1) * 344266541818936743545452625920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60019741844433313940843534483455 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082E0AtanValue.lo))) = N3.frac (-155366596240) 1099511627776 := root129_rdn_cert (-155366596240 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (211856333427037996027970846720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-155366595964 : Int)-1) * 211856333427037996027970846720000 < (-29936379503828852371526377572559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209991440050056062620059845001215 rfl
  have hInt84 : (-29936379503828852371526377572559 : Int) * 1099511627776 ≤ (-155366595964 : Int) * 211856333427037996027970846720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1864893376981933407911001718784 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082E0AtanValue.hi))) = N3.frac (-155366595964) 1099511627776 := root129_rup_cert (-155366595964 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082E0.g.lo = N3.frac (-9710412265) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-155366596240 : Int) * 68719476736 = (-9710412265 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082E0AtanValue.lo))) = q11EdgeS001G017082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082E0.g.hi = N3.frac (-38841648991) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-155366595964 : Int) * 274877906944 = (-38841648991 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082E0AtanValue.hi))) = q11EdgeS001G017082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082E0.l.lo = N3.frac (241053065465) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (241053065465 : Int) * 274877906944 = (241053065465 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E0LogValue.lo) = q11EdgeS001G017082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082E0.l.hi = N3.frac (1928424523949) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1928424523949 : Int) * 2199023255552 = (1928424523949 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E0LogValue.hi) = q11EdgeS001G017082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082E0.a.lo = N3.frac (1680955334727) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1680955334727 : Int) * 1099511627776 = (1680955334727 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G017082E0AtanValue.lo = q11EdgeS001G017082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082E0.a.hi = N3.frac (1680955334729) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1680955334729 : Int) * 1099511627776 = (1680955334729 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G017082E0AtanValue.hi = q11EdgeS001G017082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082E0_exact : edge (q11EdgeS001G017082X) q11EdgeS001G017082Y = q11EdgeS001G017082E0 := by
  rw [q11EdgeS001G017082E0U_exact]
  exact q11EdgeS001G017082E0AtU_exact

end Li2Lean.P0.Q11Data
end
