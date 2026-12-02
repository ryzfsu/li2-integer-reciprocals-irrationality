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
def q11EdgeS001G017082F04U : Rat := ((8643589079730369292789 : Rat) / 1252434383128044805000)
def q11EdgeS001G017082F04LogArgument : Rat := ((74727589864936317029484972006511104007398521 : Rat) / 1568591884041326121709456102087488025000000)
def q11EdgeS001G017082F04AtanArgument : Rat := ((8643589079730369292789 : Rat) / 126323733725000000000)
theorem q11EdgeS001G017082F04U_exact : q11EdgeS001G017082X + frequencyEdge 4 = q11EdgeS001G017082F04U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007634355654167670289 : Int) * 2 + (9 : Int) * 1252434383128044805000) * (1252434383128044805000 : Int) = (8643589079730369292789 : Int) * 1252434383128044805000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G017082X + frequencyEdge 4) = N3.frac (8643589079730369292789) (1252434383128044805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082F04U = N3.frac (8643589079730369292789) (1252434383128044805000) := rfl
  have hInt9 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8643589079730369292789 : Int) * 1252434383128044805000 = (8643589079730369292789 : Int) * 1252434383128044805000 := rfl
  have hBridge12 : (q11EdgeS001G017082X + frequencyEdge 4) = q11EdgeS001G017082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G017082F04LogArgument_exact : q11EdgeS001G017082F04U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082F04LogArgument := by
  have hBridge1 : q11EdgeS001G017082F04U = N3.frac (8643589079730369292789) (1252434383128044805000) := rfl
  have hInt2 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8643589079730369292789 : Int) * (8643589079730369292789 : Int) * (1568591884041326121709456102087488025000000 : Int) = (74711632179234092327109347006511104007398521 : Int) * 1252434383128044805000 * 1252434383128044805000 := rfl
  have hBridge6 : (q11EdgeS001G017082F04U * q11EdgeS001G017082F04U) = N3.frac (74711632179234092327109347006511104007398521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F04U ^ 2) = (q11EdgeS001G017082F04U * q11EdgeS001G017082F04U) := pow_two q11EdgeS001G017082F04U
  have hBridge8 : (q11EdgeS001G017082F04U ^ 2) = N3.frac (74711632179234092327109347006511104007398521) (1568591884041326121709456102087488025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((74711632179234092327109347006511104007398521 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 1568591884041326121709456102087488025000000) * (1568591884041326121709456102087488025000000 : Int) = (74727589864936317029484972006511104007398521 : Int) * 1568591884041326121709456102087488025000000 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082F04U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (74727589864936317029484972006511104007398521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082F04LogArgument = N3.frac (74727589864936317029484972006511104007398521) (1568591884041326121709456102087488025000000) := rfl
  have hInt23 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74727589864936317029484972006511104007398521 : Int) * 1568591884041326121709456102087488025000000 = (74727589864936317029484972006511104007398521 : Int) * 1568591884041326121709456102087488025000000 := rfl
  have hBridge26 : ((q11EdgeS001G017082F04U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082F04AtanArgument_exact : q11EdgeS001G017082F04U / q11EdgeS001G017082Y = q11EdgeS001G017082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G017082F04U = N3.frac (8643589079730369292789) (1252434383128044805000) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8643589079730369292789 : Int) * 250486876625608961 * (126323733725000000000 : Int) = (8643589079730369292789 : Int) * 1252434383128044805000 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082F04U / q11EdgeS001G017082Y) = N3.frac (8643589079730369292789) (126323733725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082F04AtanArgument = N3.frac (8643589079730369292789) (126323733725000000000) := rfl
  have hInt10 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8643589079730369292789 : Int) * 126323733725000000000 = (8643589079730369292789 : Int) * 126323733725000000000 := rfl
  have hBridge13 : (q11EdgeS001G017082F04U / q11EdgeS001G017082Y) = q11EdgeS001G017082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082F04LogK : Int := 6
def q11EdgeS001G017082F04LogDown : Rat := ((818447571593 : Rat) / 1099511627776)
def q11EdgeS001G017082F04LogUp : Rat := ((409223785797 : Rat) / 549755813888)
def q11EdgeS001G017082F04LogY : Rat := ((-281064056183 : Rat) / 1917959199369)
theorem q11EdgeS001G017082F04LogK_exact : logRed q11EdgeS001G017082F04LogArgument = q11EdgeS001G017082F04LogK := by
  have hBridge1 : q11EdgeS001G017082F04LogArgument = N3.frac (74727589864936317029484972006511104007398521) (1568591884041326121709456102087488025000000) := rfl
  have hInt2 : (1568591884041326121709456102087488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-545786194431656335784826006032439064456119 : Int) * 74727589864936317029484972006511104007398521 + (26001209942737836440535220955886929650353238 : Int) * 1568591884041326121709456102087488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082F04LogArgument.num = (74727589864936317029484972006511104007398521 : Int) ∧ q11EdgeS001G017082F04LogArgument.den = (1568591884041326121709456102087488025000000 : Nat) := N3.canonical hInt2 (-545786194431656335784826006032439064456119) (26001209942737836440535220955886929650353238) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74727589864936317029484972006511104007398521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74727589864936317029484972006511104007398521 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74727589864936317029484972006511104007398521 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1568591884041326121709456102087488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1568591884041326121709456102087488025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1568591884041326121709456102087488025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50194940289322435894702595266799616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74727589864936317029484972006511104007398521 : Int) * 1 * (50194940289322435894702595266799616800000000 : Int) = (74727589864936317029484972006511104007398521 : Int) * 1568591884041326121709456102087488025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G017082F04LogArgument / pow2z (5 : Int)) = N3.frac (74727589864936317029484972006511104007398521) (50194940289322435894702595266799616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50194940289322435894702595266799616800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50194940289322435894702595266799616799999999 rfl
  have hInt41 : (4 : Int) * 50194940289322435894702595266799616800000000 < (74727589864936317029484972006511104007398521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23403008437519207509644534952334844822195562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G017082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G017082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74727589864936317029484972006511104007398521 : Int) - (Nat.log2 1568591884041326121709456102087488025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G017082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G017082F04LogDown_exact : rdn (q11EdgeS001G017082F04LogArgument / pow2z q11EdgeS001G017082F04LogK) = q11EdgeS001G017082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G017082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G017082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F04LogArgument = N3.frac (74727589864936317029484972006511104007398521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100389880578644871789405190533599233600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74727589864936317029484972006511104007398521 : Int) * 1 * (100389880578644871789405190533599233600000000 : Int) = (74727589864936317029484972006511104007398521 : Int) * 1568591884041326121709456102087488025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F04LogArgument / pow2z q11EdgeS001G017082F04LogK) = N3.frac (74727589864936317029484972006511104007398521) (100389880578644871789405190533599233600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100389880578644871789405190533599233600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818447571593 : Int) * 100389880578644871789405190533599233600000000 ≤ (74727589864936317029484972006511104007398521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70280952885899859675052223987653447044919296 rfl
  have hInt18 : (74727589864936317029484972006511104007398521 : Int) * 1099511627776 < ((818447571593 : Int)+1) * 100389880578644871789405190533599233600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30108927692745012114352966545945786555080703 rfl
  have hBridge19 : (rdn (q11EdgeS001G017082F04LogArgument / pow2z q11EdgeS001G017082F04LogK)) = N3.frac (818447571593) 1099511627776 := root129_rdn_cert (818447571593 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082F04LogDown = N3.frac (818447571593) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818447571593 : Int) * 1099511627776 = (818447571593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G017082F04LogArgument / pow2z q11EdgeS001G017082F04LogK)) = q11EdgeS001G017082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082F04LogUp_exact : rup (q11EdgeS001G017082F04LogArgument / pow2z q11EdgeS001G017082F04LogK) = q11EdgeS001G017082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G017082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G017082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F04LogArgument = N3.frac (74727589864936317029484972006511104007398521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100389880578644871789405190533599233600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74727589864936317029484972006511104007398521 : Int) * 1 * (100389880578644871789405190533599233600000000 : Int) = (74727589864936317029484972006511104007398521 : Int) * 1568591884041326121709456102087488025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F04LogArgument / pow2z q11EdgeS001G017082F04LogK) = N3.frac (74727589864936317029484972006511104007398521) (100389880578644871789405190533599233600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100389880578644871789405190533599233600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818447571594 : Int)-1) * 100389880578644871789405190533599233600000000 < (74727589864936317029484972006511104007398521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70280952885899859675052223987653447044919295 rfl
  have hInt18 : (74727589864936317029484972006511104007398521 : Int) * 1099511627776 ≤ (818447571594 : Int) * 100389880578644871789405190533599233600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30108927692745012114352966545945786555080704 rfl
  have hBridge19 : (rup (q11EdgeS001G017082F04LogArgument / pow2z q11EdgeS001G017082F04LogK)) = N3.frac (818447571594) 1099511627776 := root129_rup_cert (818447571594 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082F04LogUp = N3.frac (409223785797) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818447571594 : Int) * 549755813888 = (409223785797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G017082F04LogArgument / pow2z q11EdgeS001G017082F04LogK)) = q11EdgeS001G017082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082F04LogY_exact : logCoordinate q11EdgeS001G017082F04LogDown = q11EdgeS001G017082F04LogY := by
  have hBridge1 : q11EdgeS001G017082F04LogDown = N3.frac (818447571593) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818447571593 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-281064056183 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082F04LogDown - (1 : Rat)) = N3.frac (-281064056183) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818447571593 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1917959199369 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082F04LogDown + (1 : Rat)) = N3.frac (1917959199369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-281064056183 : Int) * 1099511627776 * (1917959199369 : Int) = (-281064056183 : Int) * 1099511627776 * (1917959199369 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082F04LogDown - (1 : Rat)) / (q11EdgeS001G017082F04LogDown + (1 : Rat))) = N3.frac (-281064056183) (1917959199369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082F04LogDown = ((q11EdgeS001G017082F04LogDown - (1 : Rat)) / (q11EdgeS001G017082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082F04LogDown = N3.frac (-281064056183) (1917959199369) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082F04LogY = N3.frac (-281064056183) (1917959199369) := rfl
  have hInt23 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-281064056183 : Int) * 1917959199369 = (-281064056183 : Int) * 1917959199369 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082F04LogDown = q11EdgeS001G017082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082F04LogH0 : Rat := ((87070542248064138028927817960855516422141643963281141517255767287851788250497893884011775030435750734543037724672228602199364 : Rat) / 86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795)
def q11EdgeS001G017082F04LogH1 : Rat := ((7935593870728873638060247132968801188275806583299420623382294250138346853157494862547396144801085721 : Rat) / 23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595)
def q11EdgeS001G017082F04LogH2 : Rat := ((1297562620841091478379736764014488973010871395061580516931573279127353027104 : Rat) / 6388158160979110538649979139704920436123361264797591066683819165973499734395)
def q11EdgeS001G017082F04LogH3 : Rat := ((50460112959473536550787366532819331157595537757405 : Rat) / 347317708731654151129649325563630084845393106802639)
def q11EdgeS001G017082F04LogH4 : Rat := ((1525007978814381319064636 : Rat) / 13488080798295310129993257)
def q11EdgeS001G017082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082F04LogP1 : Rat := ((78997003678040580529489 : Rat) / 3678567490444175489998161)
def q11EdgeS001G017082F04LogP2 : Rat := ((6240526590108357008158597087700457607598601121 : Rat) / 13531858781752759134921402294686886422547783381921)
def q11EdgeS001G017082F04LogP3 : Rat := ((492982901991699920865358550941668057952456071442435872461265888957169 : Rat) / 49777855799837224976493343945752626774987230634786423896237551942650647281)
def q11EdgeS001G017082F04LogP4 : Rat := ((38944172121849437681264885366999617586600336094216126386668907202173824920884678196062456641 : Rat) / 183111202089299266581294929087592205308683006935308235868368661255742667072325616986832808149650241)
def q11EdgeS001G017082F04LogP5 : Rat := ((3076472908347985467794329343836159807776715966519752248644725161017539905475652201855298176162296113443405884386449 : Rat) / 673586915141849866838961752233217127436680243366242203389234142548311744666302077834662711724643210711573193590605883206801)
def q11EdgeS001G017082F04LogP6 : Rat := ((243032141656158009802818510741118014206057525513386192839643056003028843465052841880792177422828494706762481868004694648183362418316494561 : Rat) / 2477834928029388456704114624891232148584089937965569737626768357957787554893733138313803113077302466216697115164003824436748749966740481288272692961)
theorem q11EdgeS001G017082F04LogH6_exact : hsum (q11EdgeS001G017082F04LogY ^ 2) 6 0 = q11EdgeS001G017082F04LogH6 := by
  have hBridge1 : q11EdgeS001G017082F04LogY = N3.frac (-281064056183) (1917959199369) := rfl
  have hInt2 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281064056183 : Int) * (-281064056183 : Int) * (3678567490444175489998161 : Int) = (78997003678040580529489 : Int) * 1917959199369 * 1917959199369 := rfl
  have hBridge6 : (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) = N3.frac (78997003678040580529489) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F04LogY ^ 2) = (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) := pow_two q11EdgeS001G017082F04LogY
  have hBridge8 : (q11EdgeS001G017082F04LogY ^ 2) = N3.frac (78997003678040580529489) (3678567490444175489998161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082F04LogH5_exact : hsum (q11EdgeS001G017082F04LogY ^ 2) 5 1 = q11EdgeS001G017082F04LogH5 := by
  have hBridge1 : q11EdgeS001G017082F04LogY = N3.frac (-281064056183) (1917959199369) := rfl
  have hInt2 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281064056183 : Int) * (-281064056183 : Int) * (3678567490444175489998161 : Int) = (78997003678040580529489 : Int) * 1917959199369 * 1917959199369 := rfl
  have hBridge6 : (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) = N3.frac (78997003678040580529489) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F04LogY ^ 2) = (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) := pow_two q11EdgeS001G017082F04LogY
  have hBridge8 : (q11EdgeS001G017082F04LogY ^ 2) = N3.frac (78997003678040580529489) (3678567490444175489998161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78997003678040580529489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3678567490444175489998161 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH6)) = q11EdgeS001G017082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F04LogY ^ 2) 5 0 q11EdgeS001G017082F04LogH6 q11EdgeS001G017082F04LogH5 q11EdgeS001G017082F04LogH6_exact hBridge32
theorem q11EdgeS001G017082F04LogH4_exact : hsum (q11EdgeS001G017082F04LogY ^ 2) 4 2 = q11EdgeS001G017082F04LogH4 := by
  have hBridge1 : q11EdgeS001G017082F04LogY = N3.frac (-281064056183) (1917959199369) := rfl
  have hInt2 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281064056183 : Int) * (-281064056183 : Int) * (3678567490444175489998161 : Int) = (78997003678040580529489 : Int) * 1917959199369 * 1917959199369 := rfl
  have hBridge6 : (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) = N3.frac (78997003678040580529489) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F04LogY ^ 2) = (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) := pow_two q11EdgeS001G017082F04LogY
  have hBridge8 : (q11EdgeS001G017082F04LogY ^ 2) = N3.frac (78997003678040580529489) (3678567490444175489998161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F04LogH4 = N3.frac (1525007978814381319064636) (13488080798295310129993257) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40464242394885930389979771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78997003678040580529489 : Int) * (1 : Int) * (40464242394885930389979771 : Int) = (78997003678040580529489 : Int) * 3678567490444175489998161 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH5) = N3.frac (78997003678040580529489) (40464242394885930389979771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40464242394885930389979771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13488080798295310129993257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40464242394885930389979771 + (78997003678040580529489 : Int) * 9) * (13488080798295310129993257 : Int) = (1525007978814381319064636 : Int) * 9 * 40464242394885930389979771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH5)) = N3.frac (1525007978814381319064636) (13488080798295310129993257) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13488080798295310129993257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13488080798295310129993257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1525007978814381319064636 : Int) * 13488080798295310129993257 = (1525007978814381319064636 : Int) * 13488080798295310129993257 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH5)) = q11EdgeS001G017082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F04LogY ^ 2) 4 1 q11EdgeS001G017082F04LogH5 q11EdgeS001G017082F04LogH4 q11EdgeS001G017082F04LogH5_exact hBridge32
theorem q11EdgeS001G017082F04LogH3_exact : hsum (q11EdgeS001G017082F04LogY ^ 2) 3 3 = q11EdgeS001G017082F04LogH3 := by
  have hBridge1 : q11EdgeS001G017082F04LogY = N3.frac (-281064056183) (1917959199369) := rfl
  have hInt2 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281064056183 : Int) * (-281064056183 : Int) * (3678567490444175489998161 : Int) = (78997003678040580529489 : Int) * 1917959199369 * 1917959199369 := rfl
  have hBridge6 : (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) = N3.frac (78997003678040580529489) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F04LogY ^ 2) = (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) := pow_two q11EdgeS001G017082F04LogY
  have hBridge8 : (q11EdgeS001G017082F04LogY ^ 2) = N3.frac (78997003678040580529489) (3678567490444175489998161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F04LogH3 = N3.frac (50460112959473536550787366532819331157595537757405) (347317708731654151129649325563630084845393106802639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F04LogH4 = N3.frac (1525007978814381319064636) (13488080798295310129993257) := rfl
  have hInt19 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13488080798295310129993257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49616815533093450161378475080518583549341872400377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78997003678040580529489 : Int) * (1525007978814381319064636 : Int) * (49616815533093450161378475080518583549341872400377 : Int) = (120471060911440912772698778900106801179095051004 : Int) * 3678567490444175489998161 * 13488080798295310129993257 := rfl
  have hBridge23 : ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH4) = N3.frac (120471060911440912772698778900106801179095051004) (49616815533093450161378475080518583549341872400377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49616815533093450161378475080518583549341872400377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (347317708731654151129649325563630084845393106802639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49616815533093450161378475080518583549341872400377 + (120471060911440912772698778900106801179095051004 : Int) * 7) * (347317708731654151129649325563630084845393106802639 : Int) = (50460112959473536550787366532819331157595537757405 : Int) * 7 * 49616815533093450161378475080518583549341872400377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH4)) = N3.frac (50460112959473536550787366532819331157595537757405) (347317708731654151129649325563630084845393106802639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (347317708731654151129649325563630084845393106802639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347317708731654151129649325563630084845393106802639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50460112959473536550787366532819331157595537757405 : Int) * 347317708731654151129649325563630084845393106802639 = (50460112959473536550787366532819331157595537757405 : Int) * 347317708731654151129649325563630084845393106802639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH4)) = q11EdgeS001G017082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F04LogY ^ 2) 3 2 q11EdgeS001G017082F04LogH4 q11EdgeS001G017082F04LogH3 q11EdgeS001G017082F04LogH4_exact hBridge32
theorem q11EdgeS001G017082F04LogH2_exact : hsum (q11EdgeS001G017082F04LogY ^ 2) 2 4 = q11EdgeS001G017082F04LogH2 := by
  have hBridge1 : q11EdgeS001G017082F04LogY = N3.frac (-281064056183) (1917959199369) := rfl
  have hInt2 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281064056183 : Int) * (-281064056183 : Int) * (3678567490444175489998161 : Int) = (78997003678040580529489 : Int) * 1917959199369 * 1917959199369 := rfl
  have hBridge6 : (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) = N3.frac (78997003678040580529489) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F04LogY ^ 2) = (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) := pow_two q11EdgeS001G017082F04LogY
  have hBridge8 : (q11EdgeS001G017082F04LogY ^ 2) = N3.frac (78997003678040580529489) (3678567490444175489998161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F04LogH2 = N3.frac (1297562620841091478379736764014488973010871395061580516931573279127353027104) (6388158160979110538649979139704920436123361264797591066683819165973499734395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F04LogH3 = N3.frac (50460112959473536550787366532819331157595537757405) (347317708731654151129649325563630084845393106802639) := rfl
  have hInt19 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (347317708731654151129649325563630084845393106802639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1277631632195822107729995827940984087224672252959518213336763833194699946879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78997003678040580529489 : Int) * (50460112959473536550787366532819331157595537757405 : Int) * (1277631632195822107729995827940984087224672252959518213336763833194699946879 : Int) = (3986197729053874129948187214700977157239828420412460718961889186530616045 : Int) * 3678567490444175489998161 * 347317708731654151129649325563630084845393106802639 := rfl
  have hBridge23 : ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH3) = N3.frac (3986197729053874129948187214700977157239828420412460718961889186530616045) (1277631632195822107729995827940984087224672252959518213336763833194699946879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1277631632195822107729995827940984087224672252959518213336763833194699946879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6388158160979110538649979139704920436123361264797591066683819165973499734395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1277631632195822107729995827940984087224672252959518213336763833194699946879 + (3986197729053874129948187214700977157239828420412460718961889186530616045 : Int) * 5) * (6388158160979110538649979139704920436123361264797591066683819165973499734395 : Int) = (1297562620841091478379736764014488973010871395061580516931573279127353027104 : Int) * 5 * 1277631632195822107729995827940984087224672252959518213336763833194699946879 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH3)) = N3.frac (1297562620841091478379736764014488973010871395061580516931573279127353027104) (6388158160979110538649979139704920436123361264797591066683819165973499734395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6388158160979110538649979139704920436123361264797591066683819165973499734395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6388158160979110538649979139704920436123361264797591066683819165973499734395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1297562620841091478379736764014488973010871395061580516931573279127353027104 : Int) * 6388158160979110538649979139704920436123361264797591066683819165973499734395 = (1297562620841091478379736764014488973010871395061580516931573279127353027104 : Int) * 6388158160979110538649979139704920436123361264797591066683819165973499734395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH3)) = q11EdgeS001G017082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F04LogY ^ 2) 2 3 q11EdgeS001G017082F04LogH3 q11EdgeS001G017082F04LogH2 q11EdgeS001G017082F04LogH3_exact hBridge32
theorem q11EdgeS001G017082F04LogH1_exact : hsum (q11EdgeS001G017082F04LogY ^ 2) 1 5 = q11EdgeS001G017082F04LogH1 := by
  have hBridge1 : q11EdgeS001G017082F04LogY = N3.frac (-281064056183) (1917959199369) := rfl
  have hInt2 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281064056183 : Int) * (-281064056183 : Int) * (3678567490444175489998161 : Int) = (78997003678040580529489 : Int) * 1917959199369 * 1917959199369 := rfl
  have hBridge6 : (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) = N3.frac (78997003678040580529489) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F04LogY ^ 2) = (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) := pow_two q11EdgeS001G017082F04LogY
  have hBridge8 : (q11EdgeS001G017082F04LogY ^ 2) = N3.frac (78997003678040580529489) (3678567490444175489998161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F04LogH1 = N3.frac (7935593870728873638060247132968801188275806583299420623382294250138346853157494862547396144801085721) (23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F04LogH2 = N3.frac (1297562620841091478379736764014488973010871395061580516931573279127353027104) (6388158160979110538649979139704920436123361264797591066683819165973499734395) := rfl
  have hInt19 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6388158160979110538649979139704920436123361264797591066683819165973499734395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78997003678040580529489 : Int) * (1297562620841091478379736764014488973010871395061580516931573279127353027104 : Int) * (23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595 : Int) = (102503559131071678749297388666245738959922397733457200124301518642688317285787913666214907288269856 : Int) * 3678567490444175489998161 * 6388158160979110538649979139704920436123361264797591066683819165973499734395 := rfl
  have hBridge23 : ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH2) = N3.frac (102503559131071678749297388666245738959922397733457200124301518642688317285787913666214907288269856) (23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595 + (102503559131071678749297388666245738959922397733457200124301518642688317285787913666214907288269856 : Int) * 3) * (23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595 : Int) = (7935593870728873638060247132968801188275806583299420623382294250138346853157494862547396144801085721 : Int) * 3 * 23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH2)) = N3.frac (7935593870728873638060247132968801188275806583299420623382294250138346853157494862547396144801085721) (23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7935593870728873638060247132968801188275806583299420623382294250138346853157494862547396144801085721 : Int) * 23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595 = (7935593870728873638060247132968801188275806583299420623382294250138346853157494862547396144801085721 : Int) * 23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH2)) = q11EdgeS001G017082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F04LogY ^ 2) 1 4 q11EdgeS001G017082F04LogH2 q11EdgeS001G017082F04LogH1 q11EdgeS001G017082F04LogH2_exact hBridge32
theorem q11EdgeS001G017082F04LogH0_exact : hsum (q11EdgeS001G017082F04LogY ^ 2) 0 6 = q11EdgeS001G017082F04LogH0 := by
  have hBridge1 : q11EdgeS001G017082F04LogY = N3.frac (-281064056183) (1917959199369) := rfl
  have hInt2 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281064056183 : Int) * (-281064056183 : Int) * (3678567490444175489998161 : Int) = (78997003678040580529489 : Int) * 1917959199369 * 1917959199369 := rfl
  have hBridge6 : (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) = N3.frac (78997003678040580529489) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F04LogY ^ 2) = (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) := pow_two q11EdgeS001G017082F04LogY
  have hBridge8 : (q11EdgeS001G017082F04LogY ^ 2) = N3.frac (78997003678040580529489) (3678567490444175489998161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F04LogH0 = N3.frac (87070542248064138028927817960855516422141643963281141517255767287851788250497893884011775030435750734543037724672228602199364) (86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F04LogH1 = N3.frac (7935593870728873638060247132968801188275806583299420623382294250138346853157494862547396144801085721) (23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595) := rfl
  have hInt19 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78997003678040580529489 : Int) * (7935593870728873638060247132968801188275806583299420623382294250138346853157494862547396144801085721 : Int) * (86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795 : Int) = (626888138193405117927726424259318401101012731280058748970718994151781018322460561896727025773205359891144547211140257326569 : Int) * 3678567490444175489998161 * 23499270934793405877932849232907666347947652556697890269773978194486975607615120846643543712538447595 := rfl
  have hBridge23 : ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH1) = N3.frac (626888138193405117927726424259318401101012731280058748970718994151781018322460561896727025773205359891144547211140257326569) (86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795 + (626888138193405117927726424259318401101012731280058748970718994151781018322460561896727025773205359891144547211140257326569 : Int) * 1) * (86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795 : Int) = (87070542248064138028927817960855516422141643963281141517255767287851788250497893884011775030435750734543037724672228602199364 : Int) * 1 * 86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH1)) = N3.frac (87070542248064138028927817960855516422141643963281141517255767287851788250497893884011775030435750734543037724672228602199364) (86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87070542248064138028927817960855516422141643963281141517255767287851788250497893884011775030435750734543037724672228602199364 : Int) * 86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795 = (87070542248064138028927817960855516422141643963281141517255767287851788250497893884011775030435750734543037724672228602199364 : Int) * 86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082F04LogY ^ 2) * q11EdgeS001G017082F04LogH1)) = q11EdgeS001G017082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F04LogY ^ 2) 0 5 q11EdgeS001G017082F04LogH1 q11EdgeS001G017082F04LogH0 q11EdgeS001G017082F04LogH1_exact hBridge32
theorem q11EdgeS001G017082F04LogP0_exact : (q11EdgeS001G017082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082F04LogP0 := by
  have hBridge1 : q11EdgeS001G017082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082F04LogP1_exact : (q11EdgeS001G017082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082F04LogP1 := by
  have hBridge1 : q11EdgeS001G017082F04LogP1 = N3.frac (78997003678040580529489) (3678567490444175489998161) := rfl
  have hBridge2 : q11EdgeS001G017082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082F04LogY = N3.frac (-281064056183) (1917959199369) := rfl
  have hInt4 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281064056183 : Int) * (-281064056183 : Int) * (3678567490444175489998161 : Int) = (78997003678040580529489 : Int) * 1917959199369 * 1917959199369 := rfl
  have hBridge8 : (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) = N3.frac (78997003678040580529489) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F04LogY ^ 2) = (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) := pow_two q11EdgeS001G017082F04LogY
  have hBridge10 : (q11EdgeS001G017082F04LogY ^ 2) = N3.frac (78997003678040580529489) (3678567490444175489998161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78997003678040580529489 : Int) * (3678567490444175489998161 : Int) = (78997003678040580529489 : Int) * 1 * 3678567490444175489998161 := rfl
  have hBridge15 : (q11EdgeS001G017082F04LogP0 * (q11EdgeS001G017082F04LogY ^ 2)) = N3.frac (78997003678040580529489) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78997003678040580529489 : Int) * 3678567490444175489998161 = (78997003678040580529489 : Int) * 3678567490444175489998161 := rfl
  have hBridge19 : (q11EdgeS001G017082F04LogP0 * (q11EdgeS001G017082F04LogY ^ 2)) = q11EdgeS001G017082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F04LogY ^ 2) 0 q11EdgeS001G017082F04LogP0 q11EdgeS001G017082F04LogP1 q11EdgeS001G017082F04LogP0_exact hBridge19
theorem q11EdgeS001G017082F04LogP2_exact : (q11EdgeS001G017082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082F04LogP2 := by
  have hBridge1 : q11EdgeS001G017082F04LogP2 = N3.frac (6240526590108357008158597087700457607598601121) (13531858781752759134921402294686886422547783381921) := rfl
  have hBridge2 : q11EdgeS001G017082F04LogP1 = N3.frac (78997003678040580529489) (3678567490444175489998161) := rfl
  have hBridge3 : q11EdgeS001G017082F04LogY = N3.frac (-281064056183) (1917959199369) := rfl
  have hInt4 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281064056183 : Int) * (-281064056183 : Int) * (3678567490444175489998161 : Int) = (78997003678040580529489 : Int) * 1917959199369 * 1917959199369 := rfl
  have hBridge8 : (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) = N3.frac (78997003678040580529489) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F04LogY ^ 2) = (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) := pow_two q11EdgeS001G017082F04LogY
  have hBridge10 : (q11EdgeS001G017082F04LogY ^ 2) = N3.frac (78997003678040580529489) (3678567490444175489998161) := hBridge9.trans hBridge8
  have hInt11 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13531858781752759134921402294686886422547783381921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78997003678040580529489 : Int) * (78997003678040580529489 : Int) * (13531858781752759134921402294686886422547783381921 : Int) = (6240526590108357008158597087700457607598601121 : Int) * 3678567490444175489998161 * 3678567490444175489998161 := rfl
  have hBridge15 : (q11EdgeS001G017082F04LogP1 * (q11EdgeS001G017082F04LogY ^ 2)) = N3.frac (6240526590108357008158597087700457607598601121) (13531858781752759134921402294686886422547783381921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13531858781752759134921402294686886422547783381921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13531858781752759134921402294686886422547783381921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6240526590108357008158597087700457607598601121 : Int) * 13531858781752759134921402294686886422547783381921 = (6240526590108357008158597087700457607598601121 : Int) * 13531858781752759134921402294686886422547783381921 := rfl
  have hBridge19 : (q11EdgeS001G017082F04LogP1 * (q11EdgeS001G017082F04LogY ^ 2)) = q11EdgeS001G017082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F04LogY ^ 2) 1 q11EdgeS001G017082F04LogP1 q11EdgeS001G017082F04LogP2 q11EdgeS001G017082F04LogP1_exact hBridge19
theorem q11EdgeS001G017082F04LogP3_exact : (q11EdgeS001G017082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082F04LogP3 := by
  have hBridge1 : q11EdgeS001G017082F04LogP3 = N3.frac (492982901991699920865358550941668057952456071442435872461265888957169) (49777855799837224976493343945752626774987230634786423896237551942650647281) := rfl
  have hBridge2 : q11EdgeS001G017082F04LogP2 = N3.frac (6240526590108357008158597087700457607598601121) (13531858781752759134921402294686886422547783381921) := rfl
  have hBridge3 : q11EdgeS001G017082F04LogY = N3.frac (-281064056183) (1917959199369) := rfl
  have hInt4 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281064056183 : Int) * (-281064056183 : Int) * (3678567490444175489998161 : Int) = (78997003678040580529489 : Int) * 1917959199369 * 1917959199369 := rfl
  have hBridge8 : (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) = N3.frac (78997003678040580529489) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F04LogY ^ 2) = (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) := pow_two q11EdgeS001G017082F04LogY
  have hBridge10 : (q11EdgeS001G017082F04LogY ^ 2) = N3.frac (78997003678040580529489) (3678567490444175489998161) := hBridge9.trans hBridge8
  have hInt11 : (13531858781752759134921402294686886422547783381921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49777855799837224976493343945752626774987230634786423896237551942650647281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6240526590108357008158597087700457607598601121 : Int) * (78997003678040580529489 : Int) * (49777855799837224976493343945752626774987230634786423896237551942650647281 : Int) = (492982901991699920865358550941668057952456071442435872461265888957169 : Int) * 13531858781752759134921402294686886422547783381921 * 3678567490444175489998161 := rfl
  have hBridge15 : (q11EdgeS001G017082F04LogP2 * (q11EdgeS001G017082F04LogY ^ 2)) = N3.frac (492982901991699920865358550941668057952456071442435872461265888957169) (49777855799837224976493343945752626774987230634786423896237551942650647281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49777855799837224976493343945752626774987230634786423896237551942650647281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49777855799837224976493343945752626774987230634786423896237551942650647281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (492982901991699920865358550941668057952456071442435872461265888957169 : Int) * 49777855799837224976493343945752626774987230634786423896237551942650647281 = (492982901991699920865358550941668057952456071442435872461265888957169 : Int) * 49777855799837224976493343945752626774987230634786423896237551942650647281 := rfl
  have hBridge19 : (q11EdgeS001G017082F04LogP2 * (q11EdgeS001G017082F04LogY ^ 2)) = q11EdgeS001G017082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F04LogY ^ 2) 2 q11EdgeS001G017082F04LogP2 q11EdgeS001G017082F04LogP3 q11EdgeS001G017082F04LogP2_exact hBridge19
theorem q11EdgeS001G017082F04LogP4_exact : (q11EdgeS001G017082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082F04LogP4 := by
  have hBridge1 : q11EdgeS001G017082F04LogP4 = N3.frac (38944172121849437681264885366999617586600336094216126386668907202173824920884678196062456641) (183111202089299266581294929087592205308683006935308235868368661255742667072325616986832808149650241) := rfl
  have hBridge2 : q11EdgeS001G017082F04LogP3 = N3.frac (492982901991699920865358550941668057952456071442435872461265888957169) (49777855799837224976493343945752626774987230634786423896237551942650647281) := rfl
  have hBridge3 : q11EdgeS001G017082F04LogY = N3.frac (-281064056183) (1917959199369) := rfl
  have hInt4 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281064056183 : Int) * (-281064056183 : Int) * (3678567490444175489998161 : Int) = (78997003678040580529489 : Int) * 1917959199369 * 1917959199369 := rfl
  have hBridge8 : (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) = N3.frac (78997003678040580529489) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F04LogY ^ 2) = (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) := pow_two q11EdgeS001G017082F04LogY
  have hBridge10 : (q11EdgeS001G017082F04LogY ^ 2) = N3.frac (78997003678040580529489) (3678567490444175489998161) := hBridge9.trans hBridge8
  have hInt11 : (49777855799837224976493343945752626774987230634786423896237551942650647281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183111202089299266581294929087592205308683006935308235868368661255742667072325616986832808149650241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (492982901991699920865358550941668057952456071442435872461265888957169 : Int) * (78997003678040580529489 : Int) * (183111202089299266581294929087592205308683006935308235868368661255742667072325616986832808149650241 : Int) = (38944172121849437681264885366999617586600336094216126386668907202173824920884678196062456641 : Int) * 49777855799837224976493343945752626774987230634786423896237551942650647281 * 3678567490444175489998161 := rfl
  have hBridge15 : (q11EdgeS001G017082F04LogP3 * (q11EdgeS001G017082F04LogY ^ 2)) = N3.frac (38944172121849437681264885366999617586600336094216126386668907202173824920884678196062456641) (183111202089299266581294929087592205308683006935308235868368661255742667072325616986832808149650241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183111202089299266581294929087592205308683006935308235868368661255742667072325616986832808149650241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183111202089299266581294929087592205308683006935308235868368661255742667072325616986832808149650241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38944172121849437681264885366999617586600336094216126386668907202173824920884678196062456641 : Int) * 183111202089299266581294929087592205308683006935308235868368661255742667072325616986832808149650241 = (38944172121849437681264885366999617586600336094216126386668907202173824920884678196062456641 : Int) * 183111202089299266581294929087592205308683006935308235868368661255742667072325616986832808149650241 := rfl
  have hBridge19 : (q11EdgeS001G017082F04LogP3 * (q11EdgeS001G017082F04LogY ^ 2)) = q11EdgeS001G017082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F04LogY ^ 2) 3 q11EdgeS001G017082F04LogP3 q11EdgeS001G017082F04LogP4 q11EdgeS001G017082F04LogP3_exact hBridge19
theorem q11EdgeS001G017082F04LogP5_exact : (q11EdgeS001G017082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082F04LogP5 := by
  have hBridge1 : q11EdgeS001G017082F04LogP5 = N3.frac (3076472908347985467794329343836159807776715966519752248644725161017539905475652201855298176162296113443405884386449) (673586915141849866838961752233217127436680243366242203389234142548311744666302077834662711724643210711573193590605883206801) := rfl
  have hBridge2 : q11EdgeS001G017082F04LogP4 = N3.frac (38944172121849437681264885366999617586600336094216126386668907202173824920884678196062456641) (183111202089299266581294929087592205308683006935308235868368661255742667072325616986832808149650241) := rfl
  have hBridge3 : q11EdgeS001G017082F04LogY = N3.frac (-281064056183) (1917959199369) := rfl
  have hInt4 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281064056183 : Int) * (-281064056183 : Int) * (3678567490444175489998161 : Int) = (78997003678040580529489 : Int) * 1917959199369 * 1917959199369 := rfl
  have hBridge8 : (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) = N3.frac (78997003678040580529489) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F04LogY ^ 2) = (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) := pow_two q11EdgeS001G017082F04LogY
  have hBridge10 : (q11EdgeS001G017082F04LogY ^ 2) = N3.frac (78997003678040580529489) (3678567490444175489998161) := hBridge9.trans hBridge8
  have hInt11 : (183111202089299266581294929087592205308683006935308235868368661255742667072325616986832808149650241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (673586915141849866838961752233217127436680243366242203389234142548311744666302077834662711724643210711573193590605883206801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38944172121849437681264885366999617586600336094216126386668907202173824920884678196062456641 : Int) * (78997003678040580529489 : Int) * (673586915141849866838961752233217127436680243366242203389234142548311744666302077834662711724643210711573193590605883206801 : Int) = (3076472908347985467794329343836159807776715966519752248644725161017539905475652201855298176162296113443405884386449 : Int) * 183111202089299266581294929087592205308683006935308235868368661255742667072325616986832808149650241 * 3678567490444175489998161 := rfl
  have hBridge15 : (q11EdgeS001G017082F04LogP4 * (q11EdgeS001G017082F04LogY ^ 2)) = N3.frac (3076472908347985467794329343836159807776715966519752248644725161017539905475652201855298176162296113443405884386449) (673586915141849866838961752233217127436680243366242203389234142548311744666302077834662711724643210711573193590605883206801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (673586915141849866838961752233217127436680243366242203389234142548311744666302077834662711724643210711573193590605883206801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (673586915141849866838961752233217127436680243366242203389234142548311744666302077834662711724643210711573193590605883206801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3076472908347985467794329343836159807776715966519752248644725161017539905475652201855298176162296113443405884386449 : Int) * 673586915141849866838961752233217127436680243366242203389234142548311744666302077834662711724643210711573193590605883206801 = (3076472908347985467794329343836159807776715966519752248644725161017539905475652201855298176162296113443405884386449 : Int) * 673586915141849866838961752233217127436680243366242203389234142548311744666302077834662711724643210711573193590605883206801 := rfl
  have hBridge19 : (q11EdgeS001G017082F04LogP4 * (q11EdgeS001G017082F04LogY ^ 2)) = q11EdgeS001G017082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F04LogY ^ 2) 4 q11EdgeS001G017082F04LogP4 q11EdgeS001G017082F04LogP5 q11EdgeS001G017082F04LogP4_exact hBridge19
theorem q11EdgeS001G017082F04LogP6_exact : (q11EdgeS001G017082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082F04LogP6 := by
  have hBridge1 : q11EdgeS001G017082F04LogP6 = N3.frac (243032141656158009802818510741118014206057525513386192839643056003028843465052841880792177422828494706762481868004694648183362418316494561) (2477834928029388456704114624891232148584089937965569737626768357957787554893733138313803113077302466216697115164003824436748749966740481288272692961) := rfl
  have hBridge2 : q11EdgeS001G017082F04LogP5 = N3.frac (3076472908347985467794329343836159807776715966519752248644725161017539905475652201855298176162296113443405884386449) (673586915141849866838961752233217127436680243366242203389234142548311744666302077834662711724643210711573193590605883206801) := rfl
  have hBridge3 : q11EdgeS001G017082F04LogY = N3.frac (-281064056183) (1917959199369) := rfl
  have hInt4 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281064056183 : Int) * (-281064056183 : Int) * (3678567490444175489998161 : Int) = (78997003678040580529489 : Int) * 1917959199369 * 1917959199369 := rfl
  have hBridge8 : (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) = N3.frac (78997003678040580529489) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F04LogY ^ 2) = (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) := pow_two q11EdgeS001G017082F04LogY
  have hBridge10 : (q11EdgeS001G017082F04LogY ^ 2) = N3.frac (78997003678040580529489) (3678567490444175489998161) := hBridge9.trans hBridge8
  have hInt11 : (673586915141849866838961752233217127436680243366242203389234142548311744666302077834662711724643210711573193590605883206801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2477834928029388456704114624891232148584089937965569737626768357957787554893733138313803113077302466216697115164003824436748749966740481288272692961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3076472908347985467794329343836159807776715966519752248644725161017539905475652201855298176162296113443405884386449 : Int) * (78997003678040580529489 : Int) * (2477834928029388456704114624891232148584089937965569737626768357957787554893733138313803113077302466216697115164003824436748749966740481288272692961 : Int) = (243032141656158009802818510741118014206057525513386192839643056003028843465052841880792177422828494706762481868004694648183362418316494561 : Int) * 673586915141849866838961752233217127436680243366242203389234142548311744666302077834662711724643210711573193590605883206801 * 3678567490444175489998161 := rfl
  have hBridge15 : (q11EdgeS001G017082F04LogP5 * (q11EdgeS001G017082F04LogY ^ 2)) = N3.frac (243032141656158009802818510741118014206057525513386192839643056003028843465052841880792177422828494706762481868004694648183362418316494561) (2477834928029388456704114624891232148584089937965569737626768357957787554893733138313803113077302466216697115164003824436748749966740481288272692961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2477834928029388456704114624891232148584089937965569737626768357957787554893733138313803113077302466216697115164003824436748749966740481288272692961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2477834928029388456704114624891232148584089937965569737626768357957787554893733138313803113077302466216697115164003824436748749966740481288272692961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (243032141656158009802818510741118014206057525513386192839643056003028843465052841880792177422828494706762481868004694648183362418316494561 : Int) * 2477834928029388456704114624891232148584089937965569737626768357957787554893733138313803113077302466216697115164003824436748749966740481288272692961 = (243032141656158009802818510741118014206057525513386192839643056003028843465052841880792177422828494706762481868004694648183362418316494561 : Int) * 2477834928029388456704114624891232148584089937965569737626768357957787554893733138313803113077302466216697115164003824436748749966740481288272692961 := rfl
  have hBridge19 : (q11EdgeS001G017082F04LogP5 * (q11EdgeS001G017082F04LogY ^ 2)) = q11EdgeS001G017082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F04LogY ^ 2) 5 q11EdgeS001G017082F04LogP5 q11EdgeS001G017082F04LogP6 q11EdgeS001G017082F04LogP5_exact hBridge19
def q11EdgeS001G017082F04LogPositive : QI := ⟨((4248151232607 : Rat) / 1099511627776), ((2124075616337 : Rat) / 549755813888)⟩
theorem q11EdgeS001G017082F04LogPositive_exact : logPos q11EdgeS001G017082F04LogArgument q11EdgeS001G017082F04LogK = q11EdgeS001G017082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082F04LogArgument q11EdgeS001G017082F04LogK q11EdgeS001G017082F04LogDown q11EdgeS001G017082F04LogUp q11EdgeS001G017082F04LogY q11EdgeS001G017082F04LogH0 q11EdgeS001G017082F04LogP6 q11EdgeS001G017082F04LogPositive
    q11EdgeS001G017082F04LogDown_exact q11EdgeS001G017082F04LogUp_exact q11EdgeS001G017082F04LogY_exact q11EdgeS001G017082F04LogH0_exact q11EdgeS001G017082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F04LogDown = N3.frac (818447571593) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082F04LogUp = N3.frac (409223785797) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G017082F04LogY = N3.frac (-281064056183) (1917959199369) := rfl
  have hBridge7 : q11EdgeS001G017082F04LogH0 = N3.frac (87070542248064138028927817960855516422141643963281141517255767287851788250497893884011775030435750734543037724672228602199364) (86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795) := rfl
  have hBridge8 : q11EdgeS001G017082F04LogP6 = N3.frac (243032141656158009802818510741118014206057525513386192839643056003028843465052841880792177422828494706762481868004694648183362418316494561) (2477834928029388456704114624891232148584089937965569737626768357957787554893733138313803113077302466216697115164003824436748749966740481288272692961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818447571593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818447571592 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1917959199369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917959199368 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-281064056183 : Int) * 1 < (0 : Int) * 1917959199369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281064056182 rfl
  have hBridge16 : q11EdgeS001G017082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G017082F04LogY) = N3.frac (281064056183) (1917959199369) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-281064056183) (1917959199369))
  have hInt18 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165795401627098437254066974296615756919884471293947172798001093370558365437692703790634421352729576505788979185723382438083603254349266355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-281064056183 : Int) * (87070542248064138028927817960855516422141643963281141517255767287851788250497893884011775030435750734543037724672228602199364 : Int) * (165795401627098437254066974296615756919884471293947172798001093370558365437692703790634421352729576505788979185723382438083603254349266355 : Int) = (-24472399778294174013950035106601491362418298164079633548430348840973548546214959324339057622587950379425387873878763745108381600662867612 : Int) * 1917959199369 * 86443654109870732911000091536596198021040631232001082768285048293700007232175433322115048004662545374651893177461088344872795 := rfl
  have hBridge22 : (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogH0) = N3.frac (-24472399778294174013950035106601491362418298164079633548430348840973548546214959324339057622587950379425387873878763745108381600662867612) (165795401627098437254066974296615756919884471293947172798001093370558365437692703790634421352729576505788979185723382438083603254349266355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (165795401627098437254066974296615756919884471293947172798001093370558365437692703790634421352729576505788979185723382438083603254349266355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165795401627098437254066974296615756919884471293947172798001093370558365437692703790634421352729576505788979185723382438083603254349266355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-24472399778294174013950035106601491362418298164079633548430348840973548546214959324339057622587950379425387873878763745108381600662867612 : Int) * (165795401627098437254066974296615756919884471293947172798001093370558365437692703790634421352729576505788979185723382438083603254349266355 : Int) = (-48944799556588348027900070213202982724836596328159267096860697681947097092429918648678115245175900758850775747757527490216763201325735224 : Int) * 1 * 165795401627098437254066974296615756919884471293947172798001093370558365437692703790634421352729576505788979185723382438083603254349266355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogH0)) = N3.frac (-48944799556588348027900070213202982724836596328159267096860697681947097092429918648678115245175900758850775747757527490216763201325735224) (165795401627098437254066974296615756919884471293947172798001093370558365437692703790634421352729576505788979185723382438083603254349266355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2477834928029388456704114624891232148584089937965569737626768357957787554893733138313803113077302466216697115164003824436748749966740481288272692961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4752386294731789621322914206484391370406254784391933010666572033971541018682576547835885557439242811911225569459524764245160669867621138870257219880425121941609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281064056183 : Int) * (243032141656158009802818510741118014206057525513386192839643056003028843465052841880792177422828494706762481868004694648183362418316494561 : Int) * (4752386294731789621322914206484391370406254784391933010666572033971541018682576547835885557439242811911225569459524764245160669867621138870257219880425121941609 : Int) = (68307599516721209535144846654693982513044744489824332822857908202101114277831124347446787943716772183034808313785390286704767993627557975568517920663 : Int) * 1917959199369 * 2477834928029388456704114624891232148584089937965569737626768357957787554893733138313803113077302466216697115164003824436748749966740481288272692961 := rfl
  have hBridge32 : ((-q11EdgeS001G017082F04LogY) * q11EdgeS001G017082F04LogP6) = N3.frac (68307599516721209535144846654693982513044744489824332822857908202101114277831124347446787943716772183034808313785390286704767993627557975568517920663) (4752386294731789621322914206484391370406254784391933010666572033971541018682576547835885557439242811911225569459524764245160669867621138870257219880425121941609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1917959199369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-281064056183 : Int) * (-281064056183 : Int) * (3678567490444175489998161 : Int) = (78997003678040580529489 : Int) * 1917959199369 * 1917959199369 := rfl
  have hBridge37 : (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) = N3.frac (78997003678040580529489) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G017082F04LogY ^ 2) = (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogY) := pow_two q11EdgeS001G017082F04LogY
  have hBridge39 : (q11EdgeS001G017082F04LogY ^ 2) = N3.frac (78997003678040580529489) (3678567490444175489998161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3678567490444175489998161 - (78997003678040580529489 : Int) * 1) * (3678567490444175489998161 : Int) = (3599570486766134909468672 : Int) * 1 * 3678567490444175489998161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G017082F04LogY ^ 2)) = N3.frac (3599570486766134909468672) (3678567490444175489998161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4752386294731789621322914206484391370406254784391933010666572033971541018682576547835885557439242811911225569459524764245160669867621138870257219880425121941609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3678567490444175489998161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4650329100299544604459960050206345285522708090748559351007409349909658228500201040402102036509009491863550889426720937189568863619692718817365943383327787450368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3599570486766134909468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68307599516721209535144846654693982513044744489824332822857908202101114277831124347446787943716772183034808313785390286704767993627557975568517920663 : Int) * 3678567490444175489998161 * (4650329100299544604459960050206345285522708090748559351007409349909658228500201040402102036509009491863550889426720937189568863619692718817365943383327787450368 : Int) = (68307599516721209535144846654693982513044744489824332822857908202101114277831124347446787943716772183034808313785390286704767993627557975568517920663 : Int) * 4752386294731789621322914206484391370406254784391933010666572033971541018682576547835885557439242811911225569459524764245160669867621138870257219880425121941609 * (3599570486766134909468672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G017082F04LogY) * q11EdgeS001G017082F04LogP6) / ((1 : Rat) - (q11EdgeS001G017082F04LogY ^ 2))) = N3.frac (68307599516721209535144846654693982513044744489824332822857908202101114277831124347446787943716772183034808313785390286704767993627557975568517920663) (4650329100299544604459960050206345285522708090748559351007409349909658228500201040402102036509009491863550889426720937189568863619692718817365943383327787450368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4650329100299544604459960050206345285522708090748559351007409349909658228500201040402102036509009491863550889426720937189568863619692718817365943383327787450368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2325164550149772302229980025103172642761354045374279675503704674954829114250100520201051018254504745931775444713360468594784431809846359408682971691663893725184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (68307599516721209535144846654693982513044744489824332822857908202101114277831124347446787943716772183034808313785390286704767993627557975568517920663 : Int) * (2325164550149772302229980025103172642761354045374279675503704674954829114250100520201051018254504745931775444713360468594784431809846359408682971691663893725184 : Int) = (68307599516721209535144846654693982513044744489824332822857908202101114277831124347446787943716772183034808313785390286704767993627557975568517920663 : Int) * 1 * 4650329100299544604459960050206345285522708090748559351007409349909658228500201040402102036509009491863550889426720937189568863619692718817365943383327787450368 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G017082F04LogY) * q11EdgeS001G017082F04LogP6) / ((1 : Rat) - (q11EdgeS001G017082F04LogY ^ 2)))) = N3.frac (68307599516721209535144846654693982513044744489824332822857908202101114277831124347446787943716772183034808313785390286704767993627557975568517920663) (2325164550149772302229980025103172642761354045374279675503704674954829114250100520201051018254504745931775444713360468594784431809846359408682971691663893725184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G017082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G017082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G017082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G017082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409223785797 : Int) * 1099511627776 - (818447571593 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G017082F04LogUp - q11EdgeS001G017082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818447571593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818447571593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818447571593 : Int) = (1 : Int) * 1099511627776 * (818447571593 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G017082F04LogUp - q11EdgeS001G017082F04LogDown) / q11EdgeS001G017082F04LogDown) = N3.frac (1) (818447571593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (165795401627098437254066974296615756919884471293947172798001093370558365437692703790634421352729576505788979185723382438083603254349266355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2325164550149772302229980025103172642761354045374279675503704674954829114250100520201051018254504745931775444713360468594784431809846359408682971691663893725184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-48944799556588348027900070213202982724836596328159267096860697681947097092429918648678115245175900758850775747757527490216763201325735224 : Int) * 2325164550149772302229980025103172642761354045374279675503704674954829114250100520201051018254504745931775444713360468594784431809846359408682971691663893725184 - (68307599516721209535144846654693982513044744489824332822857908202101114277831124347446787943716772183034808313785390286704767993627557975568517920663 : Int) * 165795401627098437254066974296615756919884471293947172798001093370558365437692703790634421352729576505788979185723382438083603254349266355) * (895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840 : Int) = (-264270383973167861798899428813091928178518479453904618583496351344365060468322073400283808001658341173218772347810640831793843676848675838513775634027483791809047 : Int) * 165795401627098437254066974296615756919884471293947172798001093370558365437692703790634421352729576505788979185723382438083603254349266355 * 2325164550149772302229980025103172642761354045374279675503704674954829114250100520201051018254504745931775444713360468594784431809846359408682971691663893725184 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082F04LogY) * q11EdgeS001G017082F04LogP6) / ((1 : Rat) - (q11EdgeS001G017082F04LogY ^ 2))))) = N3.frac (-264270383973167861798899428813091928178518479453904618583496351344365060468322073400283808001658341173218772347810640831793843676848675838513775634027483791809047) (895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G017082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (85371813946501001010755759207222124811470156428251044756786947236786766909245367076626266672895844190953592893089654961489868759802899205431265268448886784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-264270383973167861798899428813091928178518479453904618583496351344365060468322073400283808001658341173218772347810640831793843676848675838513775634027483791809047 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840) * (85371813946501001010755759207222124811470156428251044756786947236786766909245367076626266672895844190953592893089654961489868759802899205431265268448886784000000000000000000000 : Int) = (329848605039629512316944639734085585745279026025139033929093934621242892331253568991163437191573644613344723031902589245323827291819560836572859313681487928649895128420564535193 : Int) * 895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082F04LogY) * q11EdgeS001G017082F04LogP6) / ((1 : Rat) - (q11EdgeS001G017082F04LogY ^ 2))))) + ((q11EdgeS001G017082F04LogK : Rat) * L2.lo)) = N3.frac (329848605039629512316944639734085585745279026025139033929093934621242892331253568991163437191573644613344723031902589245323827291819560836572859313681487928649895128420564535193) (85371813946501001010755759207222124811470156428251044756786947236786766909245367076626266672895844190953592893089654961489868759802899205431265268448886784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (165795401627098437254066974296615756919884471293947172798001093370558365437692703790634421352729576505788979185723382438083603254349266355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2325164550149772302229980025103172642761354045374279675503704674954829114250100520201051018254504745931775444713360468594784431809846359408682971691663893725184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-48944799556588348027900070213202982724836596328159267096860697681947097092429918648678115245175900758850775747757527490216763201325735224 : Int) * 2325164550149772302229980025103172642761354045374279675503704674954829114250100520201051018254504745931775444713360468594784431809846359408682971691663893725184 + (68307599516721209535144846654693982513044744489824332822857908202101114277831124347446787943716772183034808313785390286704767993627557975568517920663 : Int) * 165795401627098437254066974296615756919884471293947172798001093370558365437692703790634421352729576505788979185723382438083603254349266355) * (895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840 : Int) = (-264270383920571010171024097471030396254404112918860165326331615070764471152704215406353842254124314456556857766873838430179093156086004483420555992839724992898537 : Int) * 165795401627098437254066974296615756919884471293947172798001093370558365437692703790634421352729576505788979185723382438083603254349266355 * 2325164550149772302229980025103172642761354045374279675503704674954829114250100520201051018254504745931775444713360468594784431809846359408682971691663893725184 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082F04LogY) * q11EdgeS001G017082F04LogP6) / ((1 : Rat) - (q11EdgeS001G017082F04LogY ^ 2))))) = N3.frac (-264270383920571010171024097471030396254404112918860165326331615070764471152704215406353842254124314456556857766873838430179093156086004483420555992839724992898537) (895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818447571593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-264270383920571010171024097471030396254404112918860165326331615070764471152704215406353842254124314456556857766873838430179093156086004483420555992839724992898537 : Int) * 818447571593 + (1 : Int) * 895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840) * (895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840 : Int) = (-264270383919477246339499377380848366382894142057626210260005977065128771169038873061935374073421200107805204475726123429429156560618633238531566396030020351239657 : Int) * 895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840 * 818447571593 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082F04LogY) * q11EdgeS001G017082F04LogP6) / ((1 : Rat) - (q11EdgeS001G017082F04LogY ^ 2))))) + ((q11EdgeS001G017082F04LogUp - q11EdgeS001G017082F04LogDown) / q11EdgeS001G017082F04LogDown)) = N3.frac (-264270383919477246339499377380848366382894142057626210260005977065128771169038873061935374073421200107805204475726123429429156560618633238531566396030020351239657) (895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G017082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (85371813946501001010755759207222124811470156428251044756786947236786766909245367076626266672895844190953592893089654961489868759802899205431265268448886784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-264270383919477246339499377380848366382894142057626210260005977065128771169038873061935374073421200107805204475726123429429156560618633238531566396030020351239657 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840) * (85371813946501001010755759207222124811470156428251044756786947236786766909245367076626266672895844190953592893089654961489868759802899205431265268448886784000000000000000000000 : Int) = (329848605044749848417024288852803688754863032454264508585033904840287661174875467464664078936392796803274494047475368268062006345461634017957533507586193789818131638183113324647 : Int) * 895188351807662336358542309664721467463121307469097675068926299857609208986288700277404642027984327183733546214643780408992006246790848372342944101290599084195840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082F04LogY) * q11EdgeS001G017082F04LogP6) / ((1 : Rat) - (q11EdgeS001G017082F04LogY ^ 2))))) + ((q11EdgeS001G017082F04LogUp - q11EdgeS001G017082F04LogDown) / q11EdgeS001G017082F04LogDown)) + ((q11EdgeS001G017082F04LogK : Rat) * L2.hi)) = N3.frac (329848605044749848417024288852803688754863032454264508585033904840287661174875467464664078936392796803274494047475368268062006345461634017957533507586193789818131638183113324647) (85371813946501001010755759207222124811470156428251044756786947236786766909245367076626266672895844190953592893089654961489868759802899205431265268448886784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (85371813946501001010755759207222124811470156428251044756786947236786766909245367076626266672895844190953592893089654961489868759802899205431265268448886784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248151232607 : Int) * 85371813946501001010755759207222124811470156428251044756786947236786766909245367076626266672895844190953592893089654961489868759802899205431265268448886784000000000000000000000 ≤ (329848605039629512316944639734085585745279026025139033929093934621242892331253568991163437191573644613344723031902589245323827291819560836572859313681487928649895128420564535193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42261476971410720117571519401621489742705951314170587366918035869813189309578001027110561872264225113000982181593652767470430372674398031847841200948572773387472002912268320768 rfl
  have hInt115 : (329848605039629512316944639734085585745279026025139033929093934621242892331253568991163437191573644613344723031902589245323827291819560836572859313681487928649895128420564535193 : Int) * 1099511627776 < ((4248151232607 : Int)+1) * 85371813946501001010755759207222124811470156428251044756786947236786766909245367076626266672895844190953592893089654961489868759802899205431265268448886784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43110336975090280893184239805600635068764205114080457389868911366973577599667366049515704800631619077952610711496002194019438387128501173583424067500314010612527997087731679231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082F04LogY) * q11EdgeS001G017082F04LogP6) / ((1 : Rat) - (q11EdgeS001G017082F04LogY ^ 2))))) + ((q11EdgeS001G017082F04LogK : Rat) * L2.lo))) = N3.frac (4248151232607) 1099511627776 := root129_rdn_cert (4248151232607 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (85371813946501001010755759207222124811470156428251044756786947236786766909245367076626266672895844190953592893089654961489868759802899205431265268448886784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248151232674 : Int)-1) * 85371813946501001010755759207222124811470156428251044756786947236786766909245367076626266672895844190953592893089654961489868759802899205431265268448886784000000000000000000000 < (329848605044749848417024288852803688754863032454264508585033904840287661174875467464664078936392796803274494047475368268062006345461634017957533507586193789818131638183113324647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37590836661135299180356722271516689689075442150791836301856585310249359377483979796499800551096152965434759524478193241282197169261075032968132322897638865760406738098110595071 rfl
  have hInt119 : (329848605044749848417024288852803688754863032454264508585033904840287661174875467464664078936392796803274494047475368268062006345461634017957533507586193789818131638183113324647 : Int) * 1099511627776 ≤ (4248151232674 : Int) * 85371813946501001010755759207222124811470156428251044756786947236786766909245367076626266672895844190953592893089654961489868759802899205431265268448886784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47780977285365701830399036935705435122394714277459208454930361926537407531761387280126466121799691225518833368611461720207671590541824172463132945551247918239593261901889404928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082F04LogY) * q11EdgeS001G017082F04LogP6) / ((1 : Rat) - (q11EdgeS001G017082F04LogY ^ 2))))) + ((q11EdgeS001G017082F04LogUp - q11EdgeS001G017082F04LogDown) / q11EdgeS001G017082F04LogDown)) + ((q11EdgeS001G017082F04LogK : Rat) * L2.hi))) = N3.frac (4248151232674) 1099511627776 := root129_rup_cert (4248151232674 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G017082F04LogPositive.lo = N3.frac (4248151232607) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G017082F04LogPositive.hi = N3.frac (2124075616337) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248151232607 : Int) * 1099511627776 = (4248151232607 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082F04LogY) * q11EdgeS001G017082F04LogP6) / ((1 : Rat) - (q11EdgeS001G017082F04LogY ^ 2))))) + ((q11EdgeS001G017082F04LogK : Rat) * L2.lo))) = q11EdgeS001G017082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248151232674 : Int) * 549755813888 = (2124075616337 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G017082F04LogY * q11EdgeS001G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082F04LogY) * q11EdgeS001G017082F04LogP6) / ((1 : Rat) - (q11EdgeS001G017082F04LogY ^ 2))))) + ((q11EdgeS001G017082F04LogUp - q11EdgeS001G017082F04LogDown) / q11EdgeS001G017082F04LogDown)) + ((q11EdgeS001G017082F04LogK : Rat) * L2.hi))) = q11EdgeS001G017082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G017082F04LogValue : QI := ⟨((4248151232607 : Rat) / 1099511627776), ((2124075616337 : Rat) / 549755813888)⟩
theorem q11EdgeS001G017082F04LogValue_exact : logI q11EdgeS001G017082F04LogArgument = q11EdgeS001G017082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082F04LogArgument q11EdgeS001G017082F04LogK q11EdgeS001G017082F04LogPositive q11EdgeS001G017082F04LogValue q11EdgeS001G017082F04LogK_exact q11EdgeS001G017082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F04LogArgument = N3.frac (74727589864936317029484972006511104007398521) (1568591884041326121709456102087488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1568591884041326121709456102087488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568591884041326121709456102087488024999999 rfl
  have hInt7 : (0 : Int) * 1568591884041326121709456102087488025000000 < (74727589864936317029484972006511104007398521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74727589864936317029484972006511104007398520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082F04LogPositive.lo = N3.frac (4248151232607) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G017082F04LogPositive.hi = N3.frac (2124075616337) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G017082F04LogValue.lo = N3.frac (4248151232607) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G017082F04LogValue.hi = N3.frac (2124075616337) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4248151232607 : Int) * 1099511627776 = (4248151232607 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G017082F04LogPositive.lo = q11EdgeS001G017082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124075616337 : Int) * 549755813888 = (2124075616337 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G017082F04LogPositive.hi = q11EdgeS001G017082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082F04AtanMagnitude : Rat := ((8643589079730369292789 : Rat) / 126323733725000000000)
def q11EdgeS001G017082F04AtanReduced : Rat := ((126323733725000000000 : Rat) / 8643589079730369292789)
def q11EdgeS001G017082F04AtanRatio : Rat := ((126323733725000000000 : Rat) / 8643589079730369292789)
def q11EdgeS001G017082F04AtanDown : Rat := ((16069067237 : Rat) / 1099511627776)
def q11EdgeS001G017082F04AtanUp : Rat := ((8034533619 : Rat) / 549755813888)
def q11EdgeS001G017082F04AtanIndex : Nat := 0
theorem q11EdgeS001G017082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082F04AtanArgument = q11EdgeS001G017082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082F04AtanArgument = N3.frac (8643589079730369292789) (126323733725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (0 : Int) * 126323733725000000000 ≤ (8643589079730369292789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8643589079730369292789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082F04AtanMagnitude = N3.frac (8643589079730369292789) (126323733725000000000) := rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8643589079730369292789 : Int) * 126323733725000000000 = (8643589079730369292789 : Int) * 126323733725000000000 := rfl
  have hBridge11 : q11EdgeS001G017082F04AtanArgument = q11EdgeS001G017082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082F04AtanMagnitude = q11EdgeS001G017082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G017082F04AtanMagnitude = N3.frac (8643589079730369292789) (126323733725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (1 : Int) * 126323733725000000000 < (8643589079730369292789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8517265346005369292788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8643589079730369292789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8643589079730369292789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 126323733725000000000 * (8643589079730369292789 : Int) = (126323733725000000000 : Int) * 1 * (8643589079730369292789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082F04AtanMagnitude) = N3.frac (126323733725000000000) (8643589079730369292789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082F04AtanReduced = N3.frac (126323733725000000000) (8643589079730369292789) := rfl
  have hInt14 : (8643589079730369292789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8643589079730369292789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (126323733725000000000 : Int) * 8643589079730369292789 = (126323733725000000000 : Int) * 8643589079730369292789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082F04AtanMagnitude) = q11EdgeS001G017082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082F04AtanIndex_exact : atIdx q11EdgeS001G017082F04AtanReduced = q11EdgeS001G017082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G017082F04AtanReduced = N3.frac (126323733725000000000) (8643589079730369292789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8643589079730369292789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8643589079730369292788 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (126323733725000000000 : Int) * 8 < (1 : Int) * 8643589079730369292789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7632999209930369292788 rfl
  have hBridge13 : q11EdgeS001G017082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G017082F04AtanIndex]
theorem q11EdgeS001G017082F04AtanRatio_exact : (q11EdgeS001G017082F04AtanReduced - (q11EdgeS001G017082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082F04AtanReduced * ((q11EdgeS001G017082F04AtanIndex : Rat) / 4)) = q11EdgeS001G017082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G017082F04AtanReduced = N3.frac (126323733725000000000) (8643589079730369292789) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G017082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G017082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G017082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8643589079730369292789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8643589079730369292789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((126323733725000000000 : Int) * 1 - (0 : Int) * 8643589079730369292789) * (8643589079730369292789 : Int) = (126323733725000000000 : Int) * 8643589079730369292789 * 1 := rfl
  have hBridge16 : (q11EdgeS001G017082F04AtanReduced - ((q11EdgeS001G017082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (126323733725000000000) (8643589079730369292789) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8643589079730369292789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126323733725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8643589079730369292789 * 1 := rfl
  have hBridge22 : (q11EdgeS001G017082F04AtanReduced * ((q11EdgeS001G017082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082F04AtanReduced * ((q11EdgeS001G017082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8643589079730369292789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8643589079730369292789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (126323733725000000000 : Int) * 1 * (8643589079730369292789 : Int) = (126323733725000000000 : Int) * 8643589079730369292789 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082F04AtanReduced - ((q11EdgeS001G017082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082F04AtanReduced * ((q11EdgeS001G017082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (126323733725000000000) (8643589079730369292789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082F04AtanRatio = N3.frac (126323733725000000000) (8643589079730369292789) := rfl
  have hInt35 : (8643589079730369292789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8643589079730369292789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (126323733725000000000 : Int) * 8643589079730369292789 = (126323733725000000000 : Int) * 8643589079730369292789 := rfl
  have hBridge38 : ((q11EdgeS001G017082F04AtanReduced - ((q11EdgeS001G017082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082F04AtanReduced * ((q11EdgeS001G017082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082F04AtanDown_exact : rdn q11EdgeS001G017082F04AtanRatio = q11EdgeS001G017082F04AtanDown := by
  have hBridge1 : q11EdgeS001G017082F04AtanRatio = N3.frac (126323733725000000000) (8643589079730369292789) := rfl
  have hInt2 : 0 < (8643589079730369292789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16069067237 : Int) * 8643589079730369292789 ≤ (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3530479948933419746007 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 < ((16069067237 : Int)+1) * 8643589079730369292789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5113109130796949546781 rfl
  have hBridge5 : (rdn q11EdgeS001G017082F04AtanRatio) = N3.frac (16069067237) 1099511627776 := root129_rdn_cert (16069067237 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082F04AtanDown = N3.frac (16069067237) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16069067237 : Int) * 1099511627776 = (16069067237 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082F04AtanRatio) = q11EdgeS001G017082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082F04AtanUp_exact : rup q11EdgeS001G017082F04AtanRatio = q11EdgeS001G017082F04AtanUp := by
  have hBridge1 : q11EdgeS001G017082F04AtanRatio = N3.frac (126323733725000000000) (8643589079730369292789) := rfl
  have hInt2 : 0 < (8643589079730369292789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16069067238 : Int)-1) * 8643589079730369292789 < (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3530479948933419746006 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 ≤ (16069067238 : Int) * 8643589079730369292789 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5113109130796949546782 rfl
  have hBridge5 : (rup q11EdgeS001G017082F04AtanRatio) = N3.frac (16069067238) 1099511627776 := root129_rup_cert (16069067238 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082F04AtanUp = N3.frac (8034533619) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16069067238 : Int) * 549755813888 = (8034533619 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082F04AtanRatio) = q11EdgeS001G017082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082F04AtanH0 : Rat := ((8946858876194100722327833803585349489210970618977438916202943734675088394892593762752840224696293043848581162642743121438813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G017082F04AtanH1 : Rat := ((2466748909906372263565553529273217954663844104588595626267838793396258411647212520857553934197157083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G017082F04AtanH2 : Rat := ((1224238243061055985152956749767335312153582319896210332748311352618209716013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G017082F04AtanH3 : Rat := ((144664629769454739045779384726312373369729746073679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G017082F04AtanH4 : Rat := ((13295860081464115880440415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G017082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082F04AtanP1 : Rat := ((258214921867226814169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G017082F04AtanP2 : Rat := ((66674945874898048371542378511713259160561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G017082F04AtanP3 : Rat := ((17216465939588376339290336832482492146282598322530171280788809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G017082F04AtanP4 : Rat := ((4445548407420584277006450349209034376996191869017081556996695108839466182377834721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G017082F04AtanP5 : Rat := ((1147906934679080765462487634832309360750184312554297236303204000906359252865539152832214375133262961849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G017082F04AtanP6 : Rat := ((296406699449006674130757369733180647266848824474066442338574696210828459509610739326153764767316326106530242155033259638481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G017082F04AtanH6_exact : hsum (-q11EdgeS001G017082F04AtanDown ^ 2) 6 0 = q11EdgeS001G017082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G017082F04AtanDown = N3.frac (16069067237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16069067237 : Int) * (16069067237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258214921867226814169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F04AtanDown ^ 2) = (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) := pow_two q11EdgeS001G017082F04AtanDown
  have hBridge8 : (q11EdgeS001G017082F04AtanDown ^ 2) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F04AtanDown ^ 2)) = N3.frac (-258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082F04AtanH5_exact : hsum (-q11EdgeS001G017082F04AtanDown ^ 2) 5 1 = q11EdgeS001G017082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G017082F04AtanDown = N3.frac (16069067237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16069067237 : Int) * (16069067237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258214921867226814169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F04AtanDown ^ 2) = (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) := pow_two q11EdgeS001G017082F04AtanDown
  have hBridge8 : (q11EdgeS001G017082F04AtanDown ^ 2) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F04AtanDown ^ 2)) = N3.frac (-258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-258214921867226814169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH6)) = q11EdgeS001G017082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F04AtanDown ^ 2) 5 0 q11EdgeS001G017082F04AtanH6 q11EdgeS001G017082F04AtanH5 q11EdgeS001G017082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1979972dc713a38d : q11EdgeS001G017082F04AtanH4 = N3.frac (13295860081464115880440415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F04AtanH4_exact : hsum (-q11EdgeS001G017082F04AtanDown ^ 2) 4 2 = q11EdgeS001G017082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G017082F04AtanDown = N3.frac (16069067237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16069067237 : Int) * (16069067237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258214921867226814169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F04AtanDown ^ 2) = (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) := pow_two q11EdgeS001G017082F04AtanDown
  have hBridge8 : (q11EdgeS001G017082F04AtanDown ^ 2) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F04AtanDown ^ 2)) = N3.frac (-258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F04AtanH4 = N3.frac (13295860081464115880440415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1979972dc713a38d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-258214921867226814169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-258214921867226814169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH5) = N3.frac (-258214921867226814169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-258214921867226814169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295860081464115880440415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH5)) = N3.frac (13295860081464115880440415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295860081464115880440415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295860081464115880440415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH5)) = q11EdgeS001G017082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F04AtanDown ^ 2) 4 1 q11EdgeS001G017082F04AtanH5 q11EdgeS001G017082F04AtanH4 q11EdgeS001G017082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6191ba13c9645ab7 : q11EdgeS001G017082F04AtanH3 = N3.frac (144664629769454739045779384726312373369729746073679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F04AtanH3_exact : hsum (-q11EdgeS001G017082F04AtanDown ^ 2) 3 3 = q11EdgeS001G017082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G017082F04AtanDown = N3.frac (16069067237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16069067237 : Int) * (16069067237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258214921867226814169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F04AtanDown ^ 2) = (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) := pow_two q11EdgeS001G017082F04AtanDown
  have hBridge8 : (q11EdgeS001G017082F04AtanDown ^ 2) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F04AtanDown ^ 2)) = N3.frac (-258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F04AtanH3 = N3.frac (144664629769454739045779384726312373369729746073679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6191ba13c9645ab7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F04AtanH4 = N3.frac (13295860081464115880440415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1979972dc713a38d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-258214921867226814169 : Int) * (13295860081464115880440415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3433189472092836626487673228520796601082240135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH4) = N3.frac (-3433189472092836626487673228520796601082240135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3433189472092836626487673228520796601082240135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144664629769454739045779384726312373369729746073679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH4)) = N3.frac (144664629769454739045779384726312373369729746073679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144664629769454739045779384726312373369729746073679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144664629769454739045779384726312373369729746073679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH4)) = q11EdgeS001G017082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F04AtanDown ^ 2) 3 2 q11EdgeS001G017082F04AtanH4 q11EdgeS001G017082F04AtanH3 q11EdgeS001G017082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_289ca1b5b03753a6 : q11EdgeS001G017082F04AtanH2 = N3.frac (1224238243061055985152956749767335312153582319896210332748311352618209716013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F04AtanH2_exact : hsum (-q11EdgeS001G017082F04AtanDown ^ 2) 2 4 = q11EdgeS001G017082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G017082F04AtanDown = N3.frac (16069067237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16069067237 : Int) * (16069067237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258214921867226814169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F04AtanDown ^ 2) = (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) := pow_two q11EdgeS001G017082F04AtanDown
  have hBridge8 : (q11EdgeS001G017082F04AtanDown ^ 2) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F04AtanDown ^ 2)) = N3.frac (-258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F04AtanH2 = N3.frac (1224238243061055985152956749767335312153582319896210332748311352618209716013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_289ca1b5b03753a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F04AtanH3 = N3.frac (144664629769454739045779384726312373369729746073679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6191ba13c9645ab7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-258214921867226814169 : Int) * (144664629769454739045779384726312373369729746073679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-37354566072871049653683649501443862972804127718721045992348975515157751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH3) = N3.frac (-37354566072871049653683649501443862972804127718721045992348975515157751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-37354566072871049653683649501443862972804127718721045992348975515157751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224238243061055985152956749767335312153582319896210332748311352618209716013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH3)) = N3.frac (1224238243061055985152956749767335312153582319896210332748311352618209716013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224238243061055985152956749767335312153582319896210332748311352618209716013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224238243061055985152956749767335312153582319896210332748311352618209716013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH3)) = q11EdgeS001G017082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F04AtanDown ^ 2) 2 3 q11EdgeS001G017082F04AtanH3 q11EdgeS001G017082F04AtanH2 q11EdgeS001G017082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_52cce1da11f44fa6 : q11EdgeS001G017082F04AtanH1 = N3.frac (2466748909906372263565553529273217954663844104588595626267838793396258411647212520857553934197157083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F04AtanH1_exact : hsum (-q11EdgeS001G017082F04AtanDown ^ 2) 1 5 = q11EdgeS001G017082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G017082F04AtanDown = N3.frac (16069067237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16069067237 : Int) * (16069067237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258214921867226814169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F04AtanDown ^ 2) = (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) := pow_two q11EdgeS001G017082F04AtanDown
  have hBridge8 : (q11EdgeS001G017082F04AtanDown ^ 2) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F04AtanDown ^ 2)) = N3.frac (-258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F04AtanH1 = N3.frac (2466748909906372263565553529273217954663844104588595626267838793396258411647212520857553934197157083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_52cce1da11f44fa6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F04AtanH2 = N3.frac (1224238243061055985152956749767335312153582319896210332748311352618209716013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_289ca1b5b03753a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-258214921867226814169 : Int) * (1224238243061055985152956749767335312153582319896210332748311352618209716013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-316116582278881600696541352614737702279618733338323020994263638405371629427314418967276214588197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH2) = N3.frac (-316116582278881600696541352614737702279618733338323020994263638405371629427314418967276214588197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-316116582278881600696541352614737702279618733338323020994263638405371629427314418967276214588197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466748909906372263565553529273217954663844104588595626267838793396258411647212520857553934197157083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH2)) = N3.frac (2466748909906372263565553529273217954663844104588595626267838793396258411647212520857553934197157083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466748909906372263565553529273217954663844104588595626267838793396258411647212520857553934197157083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466748909906372263565553529273217954663844104588595626267838793396258411647212520857553934197157083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH2)) = q11EdgeS001G017082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F04AtanDown ^ 2) 1 4 q11EdgeS001G017082F04AtanH2 q11EdgeS001G017082F04AtanH1 q11EdgeS001G017082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dcf4592773cea8d5 : q11EdgeS001G017082F04AtanH0 = N3.frac (8946858876194100722327833803585349489210970618977438916202943734675088394892593762752840224696293043848581162642743121438813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F04AtanH0_exact : hsum (-q11EdgeS001G017082F04AtanDown ^ 2) 0 6 = q11EdgeS001G017082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G017082F04AtanDown = N3.frac (16069067237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16069067237 : Int) * (16069067237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258214921867226814169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F04AtanDown ^ 2) = (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) := pow_two q11EdgeS001G017082F04AtanDown
  have hBridge8 : (q11EdgeS001G017082F04AtanDown ^ 2) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F04AtanDown ^ 2)) = N3.frac (-258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F04AtanH0 = N3.frac (8946858876194100722327833803585349489210970618977438916202943734675088394892593762752840224696293043848581162642743121438813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dcf4592773cea8d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F04AtanH1 = N3.frac (2466748909906372263565553529273217954663844104588595626267838793396258411647212520857553934197157083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_52cce1da11f44fa6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-258214921867226814169 : Int) * (2466748909906372263565553529273217954663844104588595626267838793396258411647212520857553934197157083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-636951377037540829926127405086655341459953175820555755290935738255615395760976638880924419384542076823328242826943109027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH1) = N3.frac (-636951377037540829926127405086655341459953175820555755290935738255615395760976638880924419384542076823328242826943109027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-636951377037540829926127405086655341459953175820555755290935738255615395760976638880924419384542076823328242826943109027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946858876194100722327833803585349489210970618977438916202943734675088394892593762752840224696293043848581162642743121438813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH1)) = N3.frac (8946858876194100722327833803585349489210970618977438916202943734675088394892593762752840224696293043848581162642743121438813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946858876194100722327833803585349489210970618977438916202943734675088394892593762752840224696293043848581162642743121438813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946858876194100722327833803585349489210970618977438916202943734675088394892593762752840224696293043848581162642743121438813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082F04AtanDown ^ 2)) * q11EdgeS001G017082F04AtanH1)) = q11EdgeS001G017082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F04AtanDown ^ 2) 0 5 q11EdgeS001G017082F04AtanH1 q11EdgeS001G017082F04AtanH0 q11EdgeS001G017082F04AtanH1_exact hBridge33
theorem q11EdgeS001G017082F04AtanP0_exact : (q11EdgeS001G017082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G017082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_02d62f36ea34bdf0 : q11EdgeS001G017082F04AtanP1 = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F04AtanP1_exact : (q11EdgeS001G017082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G017082F04AtanP1 = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02d62f36ea34bdf0
  have hBridge2 : q11EdgeS001G017082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082F04AtanDown = N3.frac (16069067237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16069067237 : Int) * (16069067237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258214921867226814169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F04AtanDown ^ 2) = (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) := pow_two q11EdgeS001G017082F04AtanDown
  have hBridge10 : (q11EdgeS001G017082F04AtanDown ^ 2) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (258214921867226814169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258214921867226814169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F04AtanP0 * (q11EdgeS001G017082F04AtanDown ^ 2)) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258214921867226814169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (258214921867226814169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F04AtanP0 * (q11EdgeS001G017082F04AtanDown ^ 2)) = q11EdgeS001G017082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F04AtanDown ^ 2) 0 q11EdgeS001G017082F04AtanP0 q11EdgeS001G017082F04AtanP1 q11EdgeS001G017082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_25b74449b3252d5e : q11EdgeS001G017082F04AtanP2 = N3.frac (66674945874898048371542378511713259160561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F04AtanP2_exact : (q11EdgeS001G017082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G017082F04AtanP2 = N3.frac (66674945874898048371542378511713259160561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_25b74449b3252d5e
  have hBridge2 : q11EdgeS001G017082F04AtanP1 = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02d62f36ea34bdf0
  have hBridge3 : q11EdgeS001G017082F04AtanDown = N3.frac (16069067237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16069067237 : Int) * (16069067237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258214921867226814169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F04AtanDown ^ 2) = (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) := pow_two q11EdgeS001G017082F04AtanDown
  have hBridge10 : (q11EdgeS001G017082F04AtanDown ^ 2) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (258214921867226814169 : Int) * (258214921867226814169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (66674945874898048371542378511713259160561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F04AtanP1 * (q11EdgeS001G017082F04AtanDown ^ 2)) = N3.frac (66674945874898048371542378511713259160561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66674945874898048371542378511713259160561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (66674945874898048371542378511713259160561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F04AtanP1 * (q11EdgeS001G017082F04AtanDown ^ 2)) = q11EdgeS001G017082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F04AtanDown ^ 2) 1 q11EdgeS001G017082F04AtanP1 q11EdgeS001G017082F04AtanP2 q11EdgeS001G017082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ca0d6a8942ae3fe3 : q11EdgeS001G017082F04AtanP3 = N3.frac (17216465939588376339290336832482492146282598322530171280788809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F04AtanP3_exact : (q11EdgeS001G017082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G017082F04AtanP3 = N3.frac (17216465939588376339290336832482492146282598322530171280788809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca0d6a8942ae3fe3
  have hBridge2 : q11EdgeS001G017082F04AtanP2 = N3.frac (66674945874898048371542378511713259160561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_25b74449b3252d5e
  have hBridge3 : q11EdgeS001G017082F04AtanDown = N3.frac (16069067237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16069067237 : Int) * (16069067237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258214921867226814169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F04AtanDown ^ 2) = (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) := pow_two q11EdgeS001G017082F04AtanDown
  have hBridge10 : (q11EdgeS001G017082F04AtanDown ^ 2) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66674945874898048371542378511713259160561 : Int) * (258214921867226814169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (17216465939588376339290336832482492146282598322530171280788809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F04AtanP2 * (q11EdgeS001G017082F04AtanDown ^ 2)) = N3.frac (17216465939588376339290336832482492146282598322530171280788809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17216465939588376339290336832482492146282598322530171280788809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (17216465939588376339290336832482492146282598322530171280788809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F04AtanP2 * (q11EdgeS001G017082F04AtanDown ^ 2)) = q11EdgeS001G017082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F04AtanDown ^ 2) 2 q11EdgeS001G017082F04AtanP2 q11EdgeS001G017082F04AtanP3 q11EdgeS001G017082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e23441815081ffc5 : q11EdgeS001G017082F04AtanP4 = N3.frac (4445548407420584277006450349209034376996191869017081556996695108839466182377834721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F04AtanP4_exact : (q11EdgeS001G017082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G017082F04AtanP4 = N3.frac (4445548407420584277006450349209034376996191869017081556996695108839466182377834721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e23441815081ffc5
  have hBridge2 : q11EdgeS001G017082F04AtanP3 = N3.frac (17216465939588376339290336832482492146282598322530171280788809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca0d6a8942ae3fe3
  have hBridge3 : q11EdgeS001G017082F04AtanDown = N3.frac (16069067237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16069067237 : Int) * (16069067237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258214921867226814169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F04AtanDown ^ 2) = (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) := pow_two q11EdgeS001G017082F04AtanDown
  have hBridge10 : (q11EdgeS001G017082F04AtanDown ^ 2) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17216465939588376339290336832482492146282598322530171280788809 : Int) * (258214921867226814169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4445548407420584277006450349209034376996191869017081556996695108839466182377834721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F04AtanP3 * (q11EdgeS001G017082F04AtanDown ^ 2)) = N3.frac (4445548407420584277006450349209034376996191869017081556996695108839466182377834721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4445548407420584277006450349209034376996191869017081556996695108839466182377834721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4445548407420584277006450349209034376996191869017081556996695108839466182377834721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F04AtanP3 * (q11EdgeS001G017082F04AtanDown ^ 2)) = q11EdgeS001G017082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F04AtanDown ^ 2) 3 q11EdgeS001G017082F04AtanP3 q11EdgeS001G017082F04AtanP4 q11EdgeS001G017082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0d8f5372dc024110 : q11EdgeS001G017082F04AtanP5 = N3.frac (1147906934679080765462487634832309360750184312554297236303204000906359252865539152832214375133262961849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F04AtanP5_exact : (q11EdgeS001G017082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G017082F04AtanP5 = N3.frac (1147906934679080765462487634832309360750184312554297236303204000906359252865539152832214375133262961849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d8f5372dc024110
  have hBridge2 : q11EdgeS001G017082F04AtanP4 = N3.frac (4445548407420584277006450349209034376996191869017081556996695108839466182377834721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e23441815081ffc5
  have hBridge3 : q11EdgeS001G017082F04AtanDown = N3.frac (16069067237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16069067237 : Int) * (16069067237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258214921867226814169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F04AtanDown ^ 2) = (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) := pow_two q11EdgeS001G017082F04AtanDown
  have hBridge10 : (q11EdgeS001G017082F04AtanDown ^ 2) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4445548407420584277006450349209034376996191869017081556996695108839466182377834721 : Int) * (258214921867226814169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1147906934679080765462487634832309360750184312554297236303204000906359252865539152832214375133262961849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F04AtanP4 * (q11EdgeS001G017082F04AtanDown ^ 2)) = N3.frac (1147906934679080765462487634832309360750184312554297236303204000906359252865539152832214375133262961849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1147906934679080765462487634832309360750184312554297236303204000906359252865539152832214375133262961849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1147906934679080765462487634832309360750184312554297236303204000906359252865539152832214375133262961849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F04AtanP4 * (q11EdgeS001G017082F04AtanDown ^ 2)) = q11EdgeS001G017082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F04AtanDown ^ 2) 4 q11EdgeS001G017082F04AtanP4 q11EdgeS001G017082F04AtanP5 q11EdgeS001G017082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_594fedc9931429fd : q11EdgeS001G017082F04AtanP6 = N3.frac (296406699449006674130757369733180647266848824474066442338574696210828459509610739326153764767316326106530242155033259638481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F04AtanP6_exact : (q11EdgeS001G017082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G017082F04AtanP6 = N3.frac (296406699449006674130757369733180647266848824474066442338574696210828459509610739326153764767316326106530242155033259638481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_594fedc9931429fd
  have hBridge2 : q11EdgeS001G017082F04AtanP5 = N3.frac (1147906934679080765462487634832309360750184312554297236303204000906359252865539152832214375133262961849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d8f5372dc024110
  have hBridge3 : q11EdgeS001G017082F04AtanDown = N3.frac (16069067237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16069067237 : Int) * (16069067237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258214921867226814169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F04AtanDown ^ 2) = (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanDown) := pow_two q11EdgeS001G017082F04AtanDown
  have hBridge10 : (q11EdgeS001G017082F04AtanDown ^ 2) = N3.frac (258214921867226814169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1147906934679080765462487634832309360750184312554297236303204000906359252865539152832214375133262961849 : Int) * (258214921867226814169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (296406699449006674130757369733180647266848824474066442338574696210828459509610739326153764767316326106530242155033259638481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F04AtanP5 * (q11EdgeS001G017082F04AtanDown ^ 2)) = N3.frac (296406699449006674130757369733180647266848824474066442338574696210828459509610739326153764767316326106530242155033259638481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (296406699449006674130757369733180647266848824474066442338574696210828459509610739326153764767316326106530242155033259638481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (296406699449006674130757369733180647266848824474066442338574696210828459509610739326153764767316326106530242155033259638481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F04AtanP5 * (q11EdgeS001G017082F04AtanDown ^ 2)) = q11EdgeS001G017082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F04AtanDown ^ 2) 5 q11EdgeS001G017082F04AtanP5 q11EdgeS001G017082F04AtanP6 q11EdgeS001G017082F04AtanP5_exact hBridge19
def q11EdgeS001G017082F04AtanSeries : QI := ⟨((2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523 : Rat) / (45045 * 2 ^ 520)), ((2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G017082F04AtanShifted : QI := ⟨((2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523 : Rat) / (45045 * 2 ^ 520)), ((2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G017082F04AtanPositive : QI := ⟨((4589178855651950698856718275985335771052312037783066671355200889119447397113520474918709358648834222995135191907708088630742074236217010313485941042941159105898579252825686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4589178855654632796562980462112231296623837455099078434907937048245232212172850353950444427610064997469023226595554628637962056765082792414550294179951459784504106992559062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G017082F04AtanValue : QI := ⟨((427760225715 : Rat) / 274877906944), ((855520451431 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8970f6d5724b0f64 : q11EdgeS001G017082F04AtanSeries.lo = N3.frac (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33d1bed358fddebf : q11EdgeS001G017082F04AtanSeries.hi = N3.frac (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F04AtanSeries_exact : atser q11EdgeS001G017082F04AtanRatio = q11EdgeS001G017082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082F04AtanRatio q11EdgeS001G017082F04AtanDown q11EdgeS001G017082F04AtanUp q11EdgeS001G017082F04AtanH0 q11EdgeS001G017082F04AtanP6 q11EdgeS001G017082F04AtanSeries
    q11EdgeS001G017082F04AtanDown_exact q11EdgeS001G017082F04AtanUp_exact q11EdgeS001G017082F04AtanH0_exact q11EdgeS001G017082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F04AtanDown = N3.frac (16069067237) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082F04AtanUp = N3.frac (8034533619) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G017082F04AtanH0 = N3.frac (8946858876194100722327833803585349489210970618977438916202943734675088394892593762752840224696293043848581162642743121438813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dcf4592773cea8d5
  have hBridge7 : q11EdgeS001G017082F04AtanP6 = N3.frac (296406699449006674130757369733180647266848824474066442338574696210828459509610739326153764767316326106530242155033259638481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_594fedc9931429fd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (16069067237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16069067237 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16069067237 : Int) * (8946858876194100722327833803585349489210970618977438916202943734675088394892593762752840224696293043848581162642743121438813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (143767676841513263169836228546374432610274692954379974130525511609821883766447496567002215783362920826258239949557871828519542278469681 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanH0) = N3.frac (143767676841513263169836228546374432610274692954379974130525511609821883766447496567002215783362920826258239949557871828519542278469681) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16069067237 : Int) * (296406699449006674130757369733180647266848824474066442338574696210828459509610739326153764767316326106530242155033259638481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4762979182943339099468888703975748570798174041588184824743940312158651643333067017929244918646687704253652885963121227102029501546997 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanP6) = N3.frac (4762979182943339099468888703975748570798174041588184824743940312158651643333067017929244918646687704253652885963121227102029501546997) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4762979182943339099468888703975748570798174041588184824743940312158651643333067017929244918646687704253652885963121227102029501546997 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4762979182943339099468888703975748570798174041588184824743940312158651643333067017929244918646687704253652885963121227102029501546997 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanP6) / (13 : Rat)) = N3.frac (4762979182943339099468888703975748570798174041588184824743940312158651643333067017929244918646687704253652885963121227102029501546997) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((143767676841513263169836228546374432610274692954379974130525511609821883766447496567002215783362920826258239949557871828519542278469681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4762979182943339099468888703975748570798174041588184824743940312158651643333067017929244918646687704253652885963121227102029501546997 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanH0) - ((q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanP6) / (13 : Rat))) = N3.frac (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((143767676841513263169836228546374432610274692954379974130525511609821883766447496567002215783362920826258239949557871828519542278469681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4762979182943339099468888703975748570798174041588184824743940312158651643333067017929244918646687704253652885963121227102029501546997 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2259457935276328324765260501283324403168878880251546721153492408774527631632110055464050337067251895745097449643507821927191275254940572347827201498706153192733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanH0) + ((q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanP6) / (13 : Rat))) = N3.frac (2259457935276328324765260501283324403168878880251546721153492408774527631632110055464050337067251895745097449643507821927191275254940572347827201498706153192733) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8034533619 : Int) * 1099511627776 - (16069067237 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G017082F04AtanUp - q11EdgeS001G017082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2259457935276328324765260501283324403168878880251546721153492408774527631632110055464050337067251895745097449643507821927191275254940572347827201498706153192733 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanH0) + ((q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G017082F04AtanUp - q11EdgeS001G017082F04AtanDown)) = N3.frac (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082F04AtanSeries.lo = N3.frac (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8970f6d5724b0f64
  have hBridge52 : q11EdgeS001G017082F04AtanSeries.hi = N3.frac (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33d1bed358fddebf
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanH0) - ((q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanP6) / (13 : Rat))) = q11EdgeS001G017082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanH0) + ((q11EdgeS001G017082F04AtanDown * q11EdgeS001G017082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G017082F04AtanUp - q11EdgeS001G017082F04AtanDown)) = q11EdgeS001G017082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d3163339755ccbf1 : q11EdgeS001G017082F04AtanShifted.lo = N3.frac (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7bc42fadbe30a790 : q11EdgeS001G017082F04AtanShifted.hi = N3.frac (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F04AtanShifted_exact : atanS q11EdgeS001G017082F04AtanReduced = q11EdgeS001G017082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082F04AtanReduced q11EdgeS001G017082F04AtanRatio q11EdgeS001G017082F04AtanIndex q11EdgeS001G017082F04AtanSeries q11EdgeS001G017082F04AtanShifted
    q11EdgeS001G017082F04AtanIndex_exact q11EdgeS001G017082F04AtanRatio_exact q11EdgeS001G017082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F04AtanSeries.lo = N3.frac (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8970f6d5724b0f64
  have hBridge5 : q11EdgeS001G017082F04AtanSeries.hi = N3.frac (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33d1bed358fddebf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G017082F04AtanSeries.lo) = N3.frac (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G017082F04AtanSeries.hi) = N3.frac (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G017082F04AtanShifted.lo = N3.frac (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3163339755ccbf1
  have hBridge17 : q11EdgeS001G017082F04AtanShifted.hi = N3.frac (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bc42fadbe30a790
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G017082F04AtanSeries.lo) = q11EdgeS001G017082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G017082F04AtanSeries.hi) = q11EdgeS001G017082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G017082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_26e709ebbfb3392f : q11EdgeS001G017082F04AtanPositive.lo = N3.frac (4589178855651950698856718275985335771052312037783066671355200889119447397113520474918709358648834222995135191907708088630742074236217010313485941042941159105898579252825686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91a77c9d2b10937c : q11EdgeS001G017082F04AtanPositive.hi = N3.frac (4589178855654632796562980462112231296623837455099078434907937048245232212172850353950444427610064997469023226595554628637962056765082792414550294179951459784504106992559062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F04AtanPositive_exact : atanP q11EdgeS001G017082F04AtanMagnitude = q11EdgeS001G017082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082F04AtanMagnitude q11EdgeS001G017082F04AtanReduced q11EdgeS001G017082F04AtanShifted q11EdgeS001G017082F04AtanPositive
    q11EdgeS001G017082F04AtanReduced_exact q11EdgeS001G017082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F04AtanMagnitude = N3.frac (8643589079730369292789) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (1 : Int) * 126323733725000000000 < (8643589079730369292789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8517265346005369292788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082F04AtanShifted.lo = N3.frac (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3163339755ccbf1
  have hBridge24 : q11EdgeS001G017082F04AtanShifted.hi = N3.frac (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bc42fadbe30a790
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2259457935416947488214244371345908450384912056493992324489836034264978356878434925439186679425571084157592445484402226039555036583266026412300742310327994170653 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4589178855651950698856718275985335771052312037783066671355200889119447397113520474918709358648834222995135191907708088630742074236217010313485941042941159105898579252825686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082F04AtanShifted.hi) = N3.frac (4589178855651950698856718275985335771052312037783066671355200889119447397113520474918709358648834222995135191907708088630742074236217010313485941042941159105898579252825686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2259457935276328324765227493837586605828919560852828169215896777428419425511274579957687077611363597590663199976221600381400797440440847917723384434260432503523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4589178855654632796562980462112231296623837455099078434907937048245232212172850353950444427610064997469023226595554628637962056765082792414550294179951459784504106992559062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082F04AtanShifted.lo) = N3.frac (4589178855654632796562980462112231296623837455099078434907937048245232212172850353950444427610064997469023226595554628637962056765082792414550294179951459784504106992559062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082F04AtanPositive.lo = N3.frac (4589178855651950698856718275985335771052312037783066671355200889119447397113520474918709358648834222995135191907708088630742074236217010313485941042941159105898579252825686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26e709ebbfb3392f
  have hBridge46 : q11EdgeS001G017082F04AtanPositive.hi = N3.frac (4589178855654632796562980462112231296623837455099078434907937048245232212172850353950444427610064997469023226595554628637962056765082792414550294179951459784504106992559062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91a77c9d2b10937c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4589178855651950698856718275985335771052312037783066671355200889119447397113520474918709358648834222995135191907708088630742074236217010313485941042941159105898579252825686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4589178855651950698856718275985335771052312037783066671355200889119447397113520474918709358648834222995135191907708088630742074236217010313485941042941159105898579252825686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082F04AtanShifted.hi) = q11EdgeS001G017082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4589178855654632796562980462112231296623837455099078434907937048245232212172850353950444427610064997469023226595554628637962056765082792414550294179951459784504106992559062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4589178855654632796562980462112231296623837455099078434907937048245232212172850353950444427610064997469023226595554628637962056765082792414550294179951459784504106992559062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082F04AtanShifted.lo) = q11EdgeS001G017082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082F04AtanValue_exact : atanI q11EdgeS001G017082F04AtanArgument = q11EdgeS001G017082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082F04AtanArgument q11EdgeS001G017082F04AtanMagnitude q11EdgeS001G017082F04AtanPositive q11EdgeS001G017082F04AtanValue
    q11EdgeS001G017082F04AtanMagnitude_exact q11EdgeS001G017082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F04AtanArgument = N3.frac (8643589079730369292789) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (0 : Int) * 126323733725000000000 ≤ (8643589079730369292789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8643589079730369292789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082F04AtanPositive.lo = N3.frac (4589178855651950698856718275985335771052312037783066671355200889119447397113520474918709358648834222995135191907708088630742074236217010313485941042941159105898579252825686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26e709ebbfb3392f
  have hBridge10 : q11EdgeS001G017082F04AtanPositive.hi = N3.frac (4589178855654632796562980462112231296623837455099078434907937048245232212172850353950444427610064997469023226595554628637962056765082792414550294179951459784504106992559062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91a77c9d2b10937c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1711040902860 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4589178855651950698856718275985335771052312037783066671355200889119447397113520474918709358648834222995135191907708088630742074236217010313485941042941159105898579252825686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 791050322095705577502995440149829610971242194765865636901573616592733759948790418114859168829283020838194700404124492906060199759964809389855320155313813440112748749737951232 rfl
  have hInt13 : (4589178855651950698856718275985335771052312037783066671355200889119447397113520474918709358648834222995135191907708088630742074236217010313485941042941159105898579252825686807 : Int) * 1099511627776 < ((1711040902860 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2157947276557928633191887157722154465260730624514331431943923576925073177232180888379478857347124034339039113326394375066143626662223341211888350349955024959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G017082F04AtanPositive.lo) = N3.frac (1711040902860) 1099511627776 := root129_rdn_cert (1711040902860 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1711040902862 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4589178855654632796562980462112231296623837455099078434907937048245232212172850353950444427610064997469023226595554628637962056765082792414550294179951459784504106992559062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 791050338308683543827297056916789843225060507719031707101895562461840132704015546766983420822658992864662134101555407761353358306368918590799298862806197945878453218101428223 rfl
  have hInt17 : (4589178855654632796562980462112231296623837455099078434907937048245232212172850353950444427610064997469023226595554628637962056765082792414550294179951459784504106992559062249 : Int) * 1099511627776 ≤ (1711040902862 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2157947260344950666867585540955194233006912311561165361743601631055966804476955759727354605353748062312571679628963460210850468115819232010944371642462640454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G017082F04AtanPositive.hi) = N3.frac (1711040902862) 1099511627776 := root129_rup_cert (1711040902862 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082F04AtanValue.lo = N3.frac (427760225715) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G017082F04AtanValue.hi = N3.frac (855520451431) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711040902860 : Int) * 274877906944 = (427760225715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082F04AtanPositive.lo) = q11EdgeS001G017082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711040902862 : Int) * 549755813888 = (855520451431 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082F04AtanPositive.hi) = q11EdgeS001G017082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082F04 : EV := ⟨⟨((56590135207 : Rat) / 8589934592), ((905442163341 : Rat) / 137438953472)⟩, ⟨((4248151232607 : Rat) / 2199023255552), ((2124075616337 : Rat) / 1099511627776)⟩, ⟨((427760225715 : Rat) / 274877906944), ((855520451431 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G017082F04AtU_exact : edge q11EdgeS001G017082F04U q11EdgeS001G017082Y = q11EdgeS001G017082F04 := by
  refine q11Edge082_exact q11EdgeS001G017082F04U q11EdgeS001G017082Y q11EdgeS001G017082F04LogArgument q11EdgeS001G017082F04AtanArgument q11EdgeS001G017082F04LogValue q11EdgeS001G017082F04AtanValue q11EdgeS001G017082F04
    q11EdgeS001G017082F04LogArgument_exact q11EdgeS001G017082F04AtanArgument_exact q11EdgeS001G017082F04LogValue_exact q11EdgeS001G017082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F04U = N3.frac (8643589079730369292789) (1252434383128044805000) := rfl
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
  have hInt18 : (0 : Int) * 1252434383128044805000 ≤ (8643589079730369292789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8643589079730369292789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082F04LogValue.lo = N3.frac (4248151232607) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G017082F04LogValue.hi = N3.frac (2124075616337) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4248151232607 : Int) * (2199023255552 : Int) = (4248151232607 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F04LogValue.lo) = N3.frac (4248151232607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124075616337 : Int) * (1099511627776 : Int) = (2124075616337 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F04LogValue.hi) = N3.frac (2124075616337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082F04AtanValue.lo = N3.frac (427760225715) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G017082F04AtanValue.hi = N3.frac (855520451431) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4248151232607 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049127977055 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F04LogValue.lo) - (1 : Rat)) = N3.frac (2049127977055) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (550826466910298789672724201472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8643589079730369292789 : Int) * (2049127977055 : Int) * (550826466910298789672724201472000 : Int) = (3542364041088516146756162913791279 : Int) * 1252434383128044805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F04LogValue.lo) - (1 : Rat))) = N3.frac (3542364041088516146756162913791279) (550826466910298789672724201472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075832943184177323579539456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (427760225715 : Int) * (1075832943184177323579539456 : Int) = (168863340160523617932421875 : Int) * 250486876625608961 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082F04AtanValue.lo) = N3.frac (168863340160523617932421875) (1075832943184177323579539456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (550826466910298789672724201472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075832943184177323579539456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (42371266685407599205594169344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3542364041088516146756162913791279 : Int) * 1075832943184177323579539456 + (168863340160523617932421875 : Int) * 550826466910298789672724201472000) * (42371266685407599205594169344000 : Int) = (279140159326977249164427916445483 : Int) * 550826466910298789672724201472000 * 1075832943184177323579539456 := rfl
  have hBridge57 : ((q11EdgeS001G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F04AtanValue.lo)) = N3.frac (279140159326977249164427916445483) (42371266685407599205594169344000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124075616337 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024563988561 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F04LogValue.hi) - (1 : Rat)) = N3.frac (1024563988561) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8643589079730369292789 : Int) * (1024563988561 : Int) * (1377066167275746974181810503680000 : Int) = (8855910103010850601061374655786629 : Int) * 1252434383128044805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F04LogValue.hi) - (1 : Rat))) = N3.frac (8855910103010850601061374655786629) (1377066167275746974181810503680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151665886368354647159078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (855520451431 : Int) * (2151665886368354647159078912 : Int) = (337726680321441997532734375 : Int) * 250486876625608961 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082F04AtanValue.hi) = N3.frac (337726680321441997532734375) (2151665886368354647159078912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151665886368354647159078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (105928166713518998013985423360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((8855910103010850601061374655786629 : Int) * 2151665886368354647159078912 + (337726680321441997532734375 : Int) * 1377066167275746974181810503680000) * (105928166713518998013985423360000 : Int) = (697850398339736421498640358137433 : Int) * 1377066167275746974181810503680000 * 2151665886368354647159078912 := rfl
  have hBridge77 : ((q11EdgeS001G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F04AtanValue.hi)) = N3.frac (697850398339736421498640358137433) (105928166713518998013985423360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42371266685407599205594169344000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7243537306496 : Int) * 42371266685407599205594169344000 ≤ (279140159326977249164427916445483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15684920919375541468878033911808 rfl
  have hInt80 : (279140159326977249164427916445483 : Int) * 1099511627776 < ((7243537306496 : Int)+1) * 42371266685407599205594169344000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26686345766032057736716135432191 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F04AtanValue.lo))) = N3.frac (7243537306496) 1099511627776 := root129_rdn_cert (7243537306496 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (105928166713518998013985423360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7243537306728 : Int)-1) * 105928166713518998013985423360000 < (697850398339736421498640358137433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81546809991666141965294405419007 rfl
  have hInt84 : (697850398339736421498640358137433 : Int) * 1099511627776 ≤ (7243537306728 : Int) * 105928166713518998013985423360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24381356721852856048691017940992 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F04AtanValue.hi))) = N3.frac (7243537306728) 1099511627776 := root129_rup_cert (7243537306728 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082F04.g.lo = N3.frac (56590135207) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7243537306496 : Int) * 8589934592 = (56590135207 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F04AtanValue.lo))) = q11EdgeS001G017082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082F04.g.hi = N3.frac (905442163341) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7243537306728 : Int) * 137438953472 = (905442163341 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F04AtanValue.hi))) = q11EdgeS001G017082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082F04.l.lo = N3.frac (4248151232607) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4248151232607 : Int) * 2199023255552 = (4248151232607 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F04LogValue.lo) = q11EdgeS001G017082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082F04.l.hi = N3.frac (2124075616337) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124075616337 : Int) * 1099511627776 = (2124075616337 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F04LogValue.hi) = q11EdgeS001G017082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082F04.a.lo = N3.frac (427760225715) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (427760225715 : Int) * 274877906944 = (427760225715 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G017082F04AtanValue.lo = q11EdgeS001G017082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082F04.a.hi = N3.frac (855520451431) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (855520451431 : Int) * 549755813888 = (855520451431 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G017082F04AtanValue.hi = q11EdgeS001G017082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082F04_exact : edge (q11EdgeS001G017082X + frequencyEdge 4) q11EdgeS001G017082Y = q11EdgeS001G017082F04 := by
  rw [q11EdgeS001G017082F04U_exact]
  exact q11EdgeS001G017082F04AtU_exact

end Li2Lean.P0.Q11Data
end
