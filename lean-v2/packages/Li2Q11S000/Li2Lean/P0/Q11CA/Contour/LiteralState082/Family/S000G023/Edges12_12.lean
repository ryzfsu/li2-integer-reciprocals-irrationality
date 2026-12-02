/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G023.Coordinates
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
def q11EdgeS000G023082F03U : Rat := ((7384360625213469429981 : Rat) / 1250406181029753845000)
def q11EdgeS000G023082F03LogArgument : Rat := ((54531444410625726305036975993786413061660361 : Rat) / 1563515617557413544393917181292284025000000)
def q11EdgeS000G023082F03AtanArgument : Rat := ((2461453541737823143327 : Rat) / 17200023975000000000)
theorem q11EdgeS000G023082F03U_exact : q11EdgeS000G023082X + frequencyEdge 3 = q11EdgeS000G023082F03U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007938991609330972481 : Int) * 2 + (7 : Int) * 1250406181029753845000) * (1250406181029753845000 : Int) = (7384360625213469429981 : Int) * 1250406181029753845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G023082X + frequencyEdge 3) = N3.frac (7384360625213469429981) (1250406181029753845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082F03U = N3.frac (7384360625213469429981) (1250406181029753845000) := rfl
  have hInt9 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7384360625213469429981 : Int) * 1250406181029753845000 = (7384360625213469429981 : Int) * 1250406181029753845000 := rfl
  have hBridge12 : (q11EdgeS000G023082X + frequencyEdge 3) = q11EdgeS000G023082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G023082F03LogArgument_exact : q11EdgeS000G023082F03U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082F03LogArgument := by
  have hBridge1 : q11EdgeS000G023082F03U = N3.frac (7384360625213469429981) (1250406181029753845000) := rfl
  have hInt2 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7384360625213469429981 : Int) * (7384360625213469429981 : Int) * (1563515617557413544393917181292284025000000 : Int) = (54528781843203061131831350993786413061660361 : Int) * 1250406181029753845000 * 1250406181029753845000 := rfl
  have hBridge6 : (q11EdgeS000G023082F03U * q11EdgeS000G023082F03U) = N3.frac (54528781843203061131831350993786413061660361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F03U ^ 2) = (q11EdgeS000G023082F03U * q11EdgeS000G023082F03U) := pow_two q11EdgeS000G023082F03U
  have hBridge8 : (q11EdgeS000G023082F03U ^ 2) = N3.frac (54528781843203061131831350993786413061660361) (1563515617557413544393917181292284025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt10 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10320014385000000 : Int) * (10320014385000000 : Int) * (62540624702296541775756687251691361 : Int) = (106502696906606928225000000000000 : Int) * 250081236205950769 * 250081236205950769 := rfl
  have hBridge14 : (q11EdgeS000G023082Y * q11EdgeS000G023082Y) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G023082Y ^ 2) = (q11EdgeS000G023082Y * q11EdgeS000G023082Y) := pow_two q11EdgeS000G023082Y
  have hBridge16 : (q11EdgeS000G023082Y ^ 2) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := hBridge15.trans hBridge14
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((54528781843203061131831350993786413061660361 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 1563515617557413544393917181292284025000000) * (1563515617557413544393917181292284025000000 : Int) = (54531444410625726305036975993786413061660361 : Int) * 1563515617557413544393917181292284025000000 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082F03U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (54531444410625726305036975993786413061660361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082F03LogArgument = N3.frac (54531444410625726305036975993786413061660361) (1563515617557413544393917181292284025000000) := rfl
  have hInt23 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54531444410625726305036975993786413061660361 : Int) * 1563515617557413544393917181292284025000000 = (54531444410625726305036975993786413061660361 : Int) * 1563515617557413544393917181292284025000000 := rfl
  have hBridge26 : ((q11EdgeS000G023082F03U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082F03AtanArgument_exact : q11EdgeS000G023082F03U / q11EdgeS000G023082Y = q11EdgeS000G023082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G023082F03U = N3.frac (7384360625213469429981) (1250406181029753845000) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7384360625213469429981 : Int) * 250081236205950769 * (17200023975000000000 : Int) = (2461453541737823143327 : Int) * 1250406181029753845000 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082F03U / q11EdgeS000G023082Y) = N3.frac (2461453541737823143327) (17200023975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082F03AtanArgument = N3.frac (2461453541737823143327) (17200023975000000000) := rfl
  have hInt10 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2461453541737823143327 : Int) * 17200023975000000000 = (2461453541737823143327 : Int) * 17200023975000000000 := rfl
  have hBridge13 : (q11EdgeS000G023082F03U / q11EdgeS000G023082Y) = q11EdgeS000G023082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082F03LogK : Int := 5
def q11EdgeS000G023082F03LogDown : Rat := ((599190101377 : Rat) / 549755813888)
def q11EdgeS000G023082F03LogUp : Rat := ((1198380202755 : Rat) / 1099511627776)
def q11EdgeS000G023082F03LogY : Rat := ((49434287489 : Rat) / 1148945915265)
theorem q11EdgeS000G023082F03LogK_exact : logRed q11EdgeS000G023082F03LogArgument = q11EdgeS000G023082F03LogK := by
  have hBridge1 : q11EdgeS000G023082F03LogArgument = N3.frac (54531444410625726305036975993786413061660361) (1563515617557413544393917181292284025000000) := rfl
  have hInt2 : (1563515617557413544393917181292284025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-217127357982411040857022898200641751426759 : Int) * 54531444410625726305036975993786413061660361 + (7572849493080996104049660223303026849889489 : Int) * 1563515617557413544393917181292284025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082F03LogArgument.num = (54531444410625726305036975993786413061660361 : Int) ∧ q11EdgeS000G023082F03LogArgument.den = (1563515617557413544393917181292284025000000 : Nat) := N3.canonical hInt2 (-217127357982411040857022898200641751426759) (7572849493080996104049660223303026849889489) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54531444410625726305036975993786413061660361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54531444410625726305036975993786413061660361 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54531444410625726305036975993786413061660361 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563515617557413544393917181292284025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563515617557413544393917181292284025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563515617557413544393917181292284025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50032499761837233420605349801353088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54531444410625726305036975993786413061660361 : Int) * 1 * (50032499761837233420605349801353088800000000 : Int) = (54531444410625726305036975993786413061660361 : Int) * 1563515617557413544393917181292284025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G023082F03LogArgument / pow2z (5 : Int)) = N3.frac (54531444410625726305036975993786413061660361) (50032499761837233420605349801353088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50032499761837233420605349801353088800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50032499761837233420605349801353088799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54531444410625726305036975993786413061660361 : Int) * 3 ≤ (4 : Int) * 50032499761837233420605349801353088800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36535665815471754767310471224053116015018917 rfl
  have hBridge42 : (q11EdgeS000G023082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50032499761837233420605349801353088800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50032499761837233420605349801353088799999999 rfl
  have hInt45 : (2 : Int) * 50032499761837233420605349801353088800000000 ≤ (54531444410625726305036975993786413061660361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63529333708202712073900228378653061584981083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G023082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G023082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54531444410625726305036975993786413061660361 : Int) - (Nat.log2 1563515617557413544393917181292284025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G023082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G023082F03LogDown_exact : rdn (q11EdgeS000G023082F03LogArgument / pow2z q11EdgeS000G023082F03LogK) = q11EdgeS000G023082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G023082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G023082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F03LogArgument = N3.frac (54531444410625726305036975993786413061660361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50032499761837233420605349801353088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54531444410625726305036975993786413061660361 : Int) * 1 * (50032499761837233420605349801353088800000000 : Int) = (54531444410625726305036975993786413061660361 : Int) * 1563515617557413544393917181292284025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F03LogArgument / pow2z q11EdgeS000G023082F03LogK) = N3.frac (54531444410625726305036975993786413061660361) (50032499761837233420605349801353088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50032499761837233420605349801353088800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198380202754 : Int) * 50032499761837233420605349801353088800000000 ≤ (54531444410625726305036975993786413061660361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23588782222003326434126107410324825165787136 rfl
  have hInt18 : (54531444410625726305036975993786413061660361 : Int) * 1099511627776 < ((1198380202754 : Int)+1) * 50032499761837233420605349801353088800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26443717539833906986479242391028263634212863 rfl
  have hBridge19 : (rdn (q11EdgeS000G023082F03LogArgument / pow2z q11EdgeS000G023082F03LogK)) = N3.frac (1198380202754) 1099511627776 := root129_rdn_cert (1198380202754 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082F03LogDown = N3.frac (599190101377) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198380202754 : Int) * 549755813888 = (599190101377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G023082F03LogArgument / pow2z q11EdgeS000G023082F03LogK)) = q11EdgeS000G023082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082F03LogUp_exact : rup (q11EdgeS000G023082F03LogArgument / pow2z q11EdgeS000G023082F03LogK) = q11EdgeS000G023082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G023082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G023082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F03LogArgument = N3.frac (54531444410625726305036975993786413061660361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50032499761837233420605349801353088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54531444410625726305036975993786413061660361 : Int) * 1 * (50032499761837233420605349801353088800000000 : Int) = (54531444410625726305036975993786413061660361 : Int) * 1563515617557413544393917181292284025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F03LogArgument / pow2z q11EdgeS000G023082F03LogK) = N3.frac (54531444410625726305036975993786413061660361) (50032499761837233420605349801353088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50032499761837233420605349801353088800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198380202755 : Int)-1) * 50032499761837233420605349801353088800000000 < (54531444410625726305036975993786413061660361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23588782222003326434126107410324825165787135 rfl
  have hInt18 : (54531444410625726305036975993786413061660361 : Int) * 1099511627776 ≤ (1198380202755 : Int) * 50032499761837233420605349801353088800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26443717539833906986479242391028263634212864 rfl
  have hBridge19 : (rup (q11EdgeS000G023082F03LogArgument / pow2z q11EdgeS000G023082F03LogK)) = N3.frac (1198380202755) 1099511627776 := root129_rup_cert (1198380202755 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082F03LogUp = N3.frac (1198380202755) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198380202755 : Int) * 1099511627776 = (1198380202755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G023082F03LogArgument / pow2z q11EdgeS000G023082F03LogK)) = q11EdgeS000G023082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082F03LogY_exact : logCoordinate q11EdgeS000G023082F03LogDown = q11EdgeS000G023082F03LogY := by
  have hBridge1 : q11EdgeS000G023082F03LogDown = N3.frac (599190101377) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((599190101377 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49434287489 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082F03LogDown - (1 : Rat)) = N3.frac (49434287489) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((599190101377 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1148945915265 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082F03LogDown + (1 : Rat)) = N3.frac (1148945915265) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49434287489 : Int) * 549755813888 * (1148945915265 : Int) = (49434287489 : Int) * 549755813888 * (1148945915265 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082F03LogDown - (1 : Rat)) / (q11EdgeS000G023082F03LogDown + (1 : Rat))) = N3.frac (49434287489) (1148945915265) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082F03LogDown = ((q11EdgeS000G023082F03LogDown - (1 : Rat)) / (q11EdgeS000G023082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082F03LogDown = N3.frac (49434287489) (1148945915265) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082F03LogY = N3.frac (49434287489) (1148945915265) := rfl
  have hInt23 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49434287489 : Int) * 1148945915265 = (49434287489 : Int) * 1148945915265 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082F03LogDown = q11EdgeS000G023082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082F03LogH0 : Rat := ((11439078020242757667652290445161137858902888500918741628942394874067038923652083517009170082935331505108869062315553780116 : Rat) / 11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375)
def q11EdgeS000G023082F03LogH1 : Rat := ((2889915501055881088548316660728370596035940538182245246558506248485304705950479775840446709664221 : Rat) / 8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375)
def q11EdgeS000G023082F03LogH2 : Rat := ((1313799777307426908335754638943801906408349345270315146548884010759458976 : Rat) / 6560311690264985579382931074328302211748070094574583547749511328694984375)
def q11EdgeS000G023082F03LogH3 : Rat := ((710972940006219739521799863542511783356855471381 : Rat) / 4969644271227748289808067736952446526645759144375)
def q11EdgeS000G023082F03LogH4 : Rat := ((179541205151374321945044 : Rat) / 1613427097582823795580275)
def q11EdgeS000G023082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082F03LogP1 : Rat := ((2443748779545101925121 : Rat) / 1320076716204128560020225)
def q11EdgeS000G023082F03LogP2 : Rat := ((5971908097528175169187122463288620290864641 : Rat) / 1742602536664275374348283492178130600252409050625)
def q11EdgeS000G023082F03LogP3 : Rat := ((14593843124889989588407445848447048495816101867225637778728546561 : Rat) / 2300369034248761177186222584504729346976596007188490334925153323048890625)
def q11EdgeS000G023082F03LogP4 : Rat := ((35663686325322588548284812102633638964323430889872076881078695719360355973079384058881 : Rat) / 3036663600788767200324598094398645265648709452587775762017474339374443116330233578837413812890625)
def q11EdgeS000G023082F03LogP5 : Rat := ((87153089931586416618835217429072417643143565231842150159687058116397910985941213655615931357351951917049601 : Rat) / 4008628914345840583587852020577066195341400504297129856581301149117801859854280506916871500993201447068959413115712890625)
def q11EdgeS000G023082F03LogP6 : Rat := ((212980257153898816247215268878996264407270132387620389367530502035286807796202036413188909477288063266446611312917943007544926721 : Rat) / 5291697693730578173783029492927330460317441675149189026427621762890811154140249829871922648353659947028414274890768005619842477366984043212890625)
theorem q11EdgeS000G023082F03LogH6_exact : hsum (q11EdgeS000G023082F03LogY ^ 2) 6 0 = q11EdgeS000G023082F03LogH6 := by
  have hBridge1 : q11EdgeS000G023082F03LogY = N3.frac (49434287489) (1148945915265) := rfl
  have hInt2 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49434287489 : Int) * (49434287489 : Int) * (1320076716204128560020225 : Int) = (2443748779545101925121 : Int) * 1148945915265 * 1148945915265 := rfl
  have hBridge6 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) = N3.frac (2443748779545101925121) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F03LogY ^ 2) = (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) := pow_two q11EdgeS000G023082F03LogY
  have hBridge8 : (q11EdgeS000G023082F03LogY ^ 2) = N3.frac (2443748779545101925121) (1320076716204128560020225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082F03LogH5_exact : hsum (q11EdgeS000G023082F03LogY ^ 2) 5 1 = q11EdgeS000G023082F03LogH5 := by
  have hBridge1 : q11EdgeS000G023082F03LogY = N3.frac (49434287489) (1148945915265) := rfl
  have hInt2 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49434287489 : Int) * (49434287489 : Int) * (1320076716204128560020225 : Int) = (2443748779545101925121 : Int) * 1148945915265 * 1148945915265 := rfl
  have hBridge6 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) = N3.frac (2443748779545101925121) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F03LogY ^ 2) = (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) := pow_two q11EdgeS000G023082F03LogY
  have hBridge8 : (q11EdgeS000G023082F03LogY ^ 2) = N3.frac (2443748779545101925121) (1320076716204128560020225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2443748779545101925121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1320076716204128560020225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH6)) = q11EdgeS000G023082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F03LogY ^ 2) 5 0 q11EdgeS000G023082F03LogH6 q11EdgeS000G023082F03LogH5 q11EdgeS000G023082F03LogH6_exact hBridge32
theorem q11EdgeS000G023082F03LogH4_exact : hsum (q11EdgeS000G023082F03LogY ^ 2) 4 2 = q11EdgeS000G023082F03LogH4 := by
  have hBridge1 : q11EdgeS000G023082F03LogY = N3.frac (49434287489) (1148945915265) := rfl
  have hInt2 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49434287489 : Int) * (49434287489 : Int) * (1320076716204128560020225 : Int) = (2443748779545101925121 : Int) * 1148945915265 * 1148945915265 := rfl
  have hBridge6 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) = N3.frac (2443748779545101925121) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F03LogY ^ 2) = (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) := pow_two q11EdgeS000G023082F03LogY
  have hBridge8 : (q11EdgeS000G023082F03LogY ^ 2) = N3.frac (2443748779545101925121) (1320076716204128560020225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F03LogH4 = N3.frac (179541205151374321945044) (1613427097582823795580275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14520843878245414160222475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2443748779545101925121 : Int) * (1 : Int) * (14520843878245414160222475 : Int) = (2443748779545101925121 : Int) * 1320076716204128560020225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH5) = N3.frac (2443748779545101925121) (14520843878245414160222475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14520843878245414160222475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1613427097582823795580275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14520843878245414160222475 + (2443748779545101925121 : Int) * 9) * (1613427097582823795580275 : Int) = (179541205151374321945044 : Int) * 9 * 14520843878245414160222475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH5)) = N3.frac (179541205151374321945044) (1613427097582823795580275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1613427097582823795580275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1613427097582823795580275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179541205151374321945044 : Int) * 1613427097582823795580275 = (179541205151374321945044 : Int) * 1613427097582823795580275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH5)) = q11EdgeS000G023082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F03LogY ^ 2) 4 1 q11EdgeS000G023082F03LogH5 q11EdgeS000G023082F03LogH4 q11EdgeS000G023082F03LogH5_exact hBridge32
theorem q11EdgeS000G023082F03LogH3_exact : hsum (q11EdgeS000G023082F03LogY ^ 2) 3 3 = q11EdgeS000G023082F03LogH3 := by
  have hBridge1 : q11EdgeS000G023082F03LogY = N3.frac (49434287489) (1148945915265) := rfl
  have hInt2 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49434287489 : Int) * (49434287489 : Int) * (1320076716204128560020225 : Int) = (2443748779545101925121 : Int) * 1148945915265 * 1148945915265 := rfl
  have hBridge6 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) = N3.frac (2443748779545101925121) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F03LogY ^ 2) = (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) := pow_two q11EdgeS000G023082F03LogY
  have hBridge8 : (q11EdgeS000G023082F03LogY ^ 2) = N3.frac (2443748779545101925121) (1320076716204128560020225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F03LogH3 = N3.frac (710972940006219739521799863542511783356855471381) (4969644271227748289808067736952446526645759144375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F03LogH4 = N3.frac (179541205151374321945044) (1613427097582823795580275) := rfl
  have hInt19 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1613427097582823795580275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (709949181603964041401152533850349503806537020625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2443748779545101925121 : Int) * (179541205151374321945044 : Int) * (709949181603964041401152533850349503806537020625 : Int) = (146251200322242588663904241737468507188350108 : Int) * 1320076716204128560020225 * 1613427097582823795580275 := rfl
  have hBridge23 : ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH4) = N3.frac (146251200322242588663904241737468507188350108) (709949181603964041401152533850349503806537020625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (709949181603964041401152533850349503806537020625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4969644271227748289808067736952446526645759144375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 709949181603964041401152533850349503806537020625 + (146251200322242588663904241737468507188350108 : Int) * 7) * (4969644271227748289808067736952446526645759144375 : Int) = (710972940006219739521799863542511783356855471381 : Int) * 7 * 709949181603964041401152533850349503806537020625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH4)) = N3.frac (710972940006219739521799863542511783356855471381) (4969644271227748289808067736952446526645759144375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4969644271227748289808067736952446526645759144375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4969644271227748289808067736952446526645759144375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (710972940006219739521799863542511783356855471381 : Int) * 4969644271227748289808067736952446526645759144375 = (710972940006219739521799863542511783356855471381 : Int) * 4969644271227748289808067736952446526645759144375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH4)) = q11EdgeS000G023082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F03LogY ^ 2) 3 2 q11EdgeS000G023082F03LogH4 q11EdgeS000G023082F03LogH3 q11EdgeS000G023082F03LogH4_exact hBridge32
theorem q11EdgeS000G023082F03LogH2_exact : hsum (q11EdgeS000G023082F03LogY ^ 2) 2 4 = q11EdgeS000G023082F03LogH2 := by
  have hBridge1 : q11EdgeS000G023082F03LogY = N3.frac (49434287489) (1148945915265) := rfl
  have hInt2 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49434287489 : Int) * (49434287489 : Int) * (1320076716204128560020225 : Int) = (2443748779545101925121 : Int) * 1148945915265 * 1148945915265 := rfl
  have hBridge6 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) = N3.frac (2443748779545101925121) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F03LogY ^ 2) = (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) := pow_two q11EdgeS000G023082F03LogY
  have hBridge8 : (q11EdgeS000G023082F03LogY ^ 2) = N3.frac (2443748779545101925121) (1320076716204128560020225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F03LogH2 = N3.frac (1313799777307426908335754638943801906408349345270315146548884010759458976) (6560311690264985579382931074328302211748070094574583547749511328694984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F03LogH3 = N3.frac (710972940006219739521799863542511783356855471381) (4969644271227748289808067736952446526645759144375) := rfl
  have hInt19 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4969644271227748289808067736952446526645759144375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6560311690264985579382931074328302211748070094574583547749511328694984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2443748779545101925121 : Int) * (710972940006219739521799863542511783356855471381 : Int) * (6560311690264985579382931074328302211748070094574583547749511328694984375 : Int) = (1737439254429792459168424078141464058735326355398436998981745020462101 : Int) * 1320076716204128560020225 * 4969644271227748289808067736952446526645759144375 := rfl
  have hBridge23 : ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH3) = N3.frac (1737439254429792459168424078141464058735326355398436998981745020462101) (6560311690264985579382931074328302211748070094574583547749511328694984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6560311690264985579382931074328302211748070094574583547749511328694984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6560311690264985579382931074328302211748070094574583547749511328694984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6560311690264985579382931074328302211748070094574583547749511328694984375 + (1737439254429792459168424078141464058735326355398436998981745020462101 : Int) * 5) * (6560311690264985579382931074328302211748070094574583547749511328694984375 : Int) = (1313799777307426908335754638943801906408349345270315146548884010759458976 : Int) * 5 * 6560311690264985579382931074328302211748070094574583547749511328694984375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH3)) = N3.frac (1313799777307426908335754638943801906408349345270315146548884010759458976) (6560311690264985579382931074328302211748070094574583547749511328694984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6560311690264985579382931074328302211748070094574583547749511328694984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6560311690264985579382931074328302211748070094574583547749511328694984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1313799777307426908335754638943801906408349345270315146548884010759458976 : Int) * 6560311690264985579382931074328302211748070094574583547749511328694984375 = (1313799777307426908335754638943801906408349345270315146548884010759458976 : Int) * 6560311690264985579382931074328302211748070094574583547749511328694984375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH3)) = q11EdgeS000G023082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F03LogY ^ 2) 2 3 q11EdgeS000G023082F03LogH3 q11EdgeS000G023082F03LogH2 q11EdgeS000G023082F03LogH3_exact hBridge32
theorem q11EdgeS000G023082F03LogH1_exact : hsum (q11EdgeS000G023082F03LogY ^ 2) 1 5 = q11EdgeS000G023082F03LogH1 := by
  have hBridge1 : q11EdgeS000G023082F03LogY = N3.frac (49434287489) (1148945915265) := rfl
  have hInt2 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49434287489 : Int) * (49434287489 : Int) * (1320076716204128560020225 : Int) = (2443748779545101925121 : Int) * 1148945915265 * 1148945915265 := rfl
  have hBridge6 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) = N3.frac (2443748779545101925121) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F03LogY ^ 2) = (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) := pow_two q11EdgeS000G023082F03LogY
  have hBridge8 : (q11EdgeS000G023082F03LogY ^ 2) = N3.frac (2443748779545101925121) (1320076716204128560020225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F03LogH1 = N3.frac (2889915501055881088548316660728370596035940538182245246558506248485304705950479775840446709664221) (8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F03LogH2 = N3.frac (1313799777307426908335754638943801906408349345270315146548884010759458976) (6560311690264985579382931074328302211748070094574583547749511328694984375) := rfl
  have hInt19 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6560311690264985579382931074328302211748070094574583547749511328694984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2443748779545101925121 : Int) * (1313799777307426908335754638943801906408349345270315146548884010759458976 : Int) * (8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375 : Int) = (3210596602361651202711064818547318814327848685223843159178790067624212648899707069078023336096 : Int) * 1320076716204128560020225 * 6560311690264985579382931074328302211748070094574583547749511328694984375 := rfl
  have hBridge23 : ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH2) = N3.frac (3210596602361651202711064818547318814327848685223843159178790067624212648899707069078023336096) (8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375 + (3210596602361651202711064818547318814327848685223843159178790067624212648899707069078023336096 : Int) * 3) * (8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375 : Int) = (2889915501055881088548316660728370596035940538182245246558506248485304705950479775840446709664221 : Int) * 3 * 8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH2)) = N3.frac (2889915501055881088548316660728370596035940538182245246558506248485304705950479775840446709664221) (8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2889915501055881088548316660728370596035940538182245246558506248485304705950479775840446709664221 : Int) * 8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375 = (2889915501055881088548316660728370596035940538182245246558506248485304705950479775840446709664221 : Int) * 8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH2)) = q11EdgeS000G023082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F03LogY ^ 2) 1 4 q11EdgeS000G023082F03LogH2 q11EdgeS000G023082F03LogH1 q11EdgeS000G023082F03LogH2_exact hBridge32
theorem q11EdgeS000G023082F03LogH0_exact : hsum (q11EdgeS000G023082F03LogY ^ 2) 0 6 = q11EdgeS000G023082F03LogH0 := by
  have hBridge1 : q11EdgeS000G023082F03LogY = N3.frac (49434287489) (1148945915265) := rfl
  have hInt2 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49434287489 : Int) * (49434287489 : Int) * (1320076716204128560020225 : Int) = (2443748779545101925121 : Int) * 1148945915265 * 1148945915265 := rfl
  have hBridge6 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) = N3.frac (2443748779545101925121) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F03LogY ^ 2) = (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) := pow_two q11EdgeS000G023082F03LogY
  have hBridge8 : (q11EdgeS000G023082F03LogY ^ 2) = N3.frac (2443748779545101925121) (1320076716204128560020225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F03LogH0 = N3.frac (11439078020242757667652290445161137858902888500918741628942394874067038923652083517009170082935331505108869062315553780116) (11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F03LogH1 = N3.frac (2889915501055881088548316660728370596035940538182245246558506248485304705950479775840446709664221) (8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375) := rfl
  have hInt19 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2443748779545101925121 : Int) * (2889915501055881088548316660728370596035940538182245246558506248485304705950479775840446709664221 : Int) * (11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375 : Int) = (7062227478693781123971719811726857373709284960260186099424930286641027030616886172166172695460711615910736022594795741 : Int) * 1320076716204128560020225 * 8660114713360558312036816787729469831664838068491064210197982375253041479904740206314106058984375 := rfl
  have hBridge23 : ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH1) = N3.frac (7062227478693781123971719811726857373709284960260186099424930286641027030616886172166172695460711615910736022594795741) (11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375 + (7062227478693781123971719811726857373709284960260186099424930286641027030616886172166172695460711615910736022594795741 : Int) * 1) * (11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375 : Int) = (11439078020242757667652290445161137858902888500918741628942394874067038923652083517009170082935331505108869062315553780116 : Int) * 1 * 11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH1)) = N3.frac (11439078020242757667652290445161137858902888500918741628942394874067038923652083517009170082935331505108869062315553780116) (11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11439078020242757667652290445161137858902888500918741628942394874067038923652083517009170082935331505108869062315553780116 : Int) * 11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375 = (11439078020242757667652290445161137858902888500918741628942394874067038923652083517009170082935331505108869062315553780116 : Int) * 11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082F03LogY ^ 2) * q11EdgeS000G023082F03LogH1)) = q11EdgeS000G023082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F03LogY ^ 2) 0 5 q11EdgeS000G023082F03LogH1 q11EdgeS000G023082F03LogH0 q11EdgeS000G023082F03LogH1_exact hBridge32
theorem q11EdgeS000G023082F03LogP0_exact : (q11EdgeS000G023082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082F03LogP0 := by
  have hBridge1 : q11EdgeS000G023082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082F03LogP1_exact : (q11EdgeS000G023082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082F03LogP1 := by
  have hBridge1 : q11EdgeS000G023082F03LogP1 = N3.frac (2443748779545101925121) (1320076716204128560020225) := rfl
  have hBridge2 : q11EdgeS000G023082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082F03LogY = N3.frac (49434287489) (1148945915265) := rfl
  have hInt4 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49434287489 : Int) * (49434287489 : Int) * (1320076716204128560020225 : Int) = (2443748779545101925121 : Int) * 1148945915265 * 1148945915265 := rfl
  have hBridge8 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) = N3.frac (2443748779545101925121) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F03LogY ^ 2) = (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) := pow_two q11EdgeS000G023082F03LogY
  have hBridge10 : (q11EdgeS000G023082F03LogY ^ 2) = N3.frac (2443748779545101925121) (1320076716204128560020225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2443748779545101925121 : Int) * (1320076716204128560020225 : Int) = (2443748779545101925121 : Int) * 1 * 1320076716204128560020225 := rfl
  have hBridge15 : (q11EdgeS000G023082F03LogP0 * (q11EdgeS000G023082F03LogY ^ 2)) = N3.frac (2443748779545101925121) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2443748779545101925121 : Int) * 1320076716204128560020225 = (2443748779545101925121 : Int) * 1320076716204128560020225 := rfl
  have hBridge19 : (q11EdgeS000G023082F03LogP0 * (q11EdgeS000G023082F03LogY ^ 2)) = q11EdgeS000G023082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F03LogY ^ 2) 0 q11EdgeS000G023082F03LogP0 q11EdgeS000G023082F03LogP1 q11EdgeS000G023082F03LogP0_exact hBridge19
theorem q11EdgeS000G023082F03LogP2_exact : (q11EdgeS000G023082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082F03LogP2 := by
  have hBridge1 : q11EdgeS000G023082F03LogP2 = N3.frac (5971908097528175169187122463288620290864641) (1742602536664275374348283492178130600252409050625) := rfl
  have hBridge2 : q11EdgeS000G023082F03LogP1 = N3.frac (2443748779545101925121) (1320076716204128560020225) := rfl
  have hBridge3 : q11EdgeS000G023082F03LogY = N3.frac (49434287489) (1148945915265) := rfl
  have hInt4 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49434287489 : Int) * (49434287489 : Int) * (1320076716204128560020225 : Int) = (2443748779545101925121 : Int) * 1148945915265 * 1148945915265 := rfl
  have hBridge8 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) = N3.frac (2443748779545101925121) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F03LogY ^ 2) = (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) := pow_two q11EdgeS000G023082F03LogY
  have hBridge10 : (q11EdgeS000G023082F03LogY ^ 2) = N3.frac (2443748779545101925121) (1320076716204128560020225) := hBridge9.trans hBridge8
  have hInt11 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1742602536664275374348283492178130600252409050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2443748779545101925121 : Int) * (2443748779545101925121 : Int) * (1742602536664275374348283492178130600252409050625 : Int) = (5971908097528175169187122463288620290864641 : Int) * 1320076716204128560020225 * 1320076716204128560020225 := rfl
  have hBridge15 : (q11EdgeS000G023082F03LogP1 * (q11EdgeS000G023082F03LogY ^ 2)) = N3.frac (5971908097528175169187122463288620290864641) (1742602536664275374348283492178130600252409050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1742602536664275374348283492178130600252409050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1742602536664275374348283492178130600252409050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5971908097528175169187122463288620290864641 : Int) * 1742602536664275374348283492178130600252409050625 = (5971908097528175169187122463288620290864641 : Int) * 1742602536664275374348283492178130600252409050625 := rfl
  have hBridge19 : (q11EdgeS000G023082F03LogP1 * (q11EdgeS000G023082F03LogY ^ 2)) = q11EdgeS000G023082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F03LogY ^ 2) 1 q11EdgeS000G023082F03LogP1 q11EdgeS000G023082F03LogP2 q11EdgeS000G023082F03LogP1_exact hBridge19
theorem q11EdgeS000G023082F03LogP3_exact : (q11EdgeS000G023082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082F03LogP3 := by
  have hBridge1 : q11EdgeS000G023082F03LogP3 = N3.frac (14593843124889989588407445848447048495816101867225637778728546561) (2300369034248761177186222584504729346976596007188490334925153323048890625) := rfl
  have hBridge2 : q11EdgeS000G023082F03LogP2 = N3.frac (5971908097528175169187122463288620290864641) (1742602536664275374348283492178130600252409050625) := rfl
  have hBridge3 : q11EdgeS000G023082F03LogY = N3.frac (49434287489) (1148945915265) := rfl
  have hInt4 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49434287489 : Int) * (49434287489 : Int) * (1320076716204128560020225 : Int) = (2443748779545101925121 : Int) * 1148945915265 * 1148945915265 := rfl
  have hBridge8 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) = N3.frac (2443748779545101925121) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F03LogY ^ 2) = (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) := pow_two q11EdgeS000G023082F03LogY
  have hBridge10 : (q11EdgeS000G023082F03LogY ^ 2) = N3.frac (2443748779545101925121) (1320076716204128560020225) := hBridge9.trans hBridge8
  have hInt11 : (1742602536664275374348283492178130600252409050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2300369034248761177186222584504729346976596007188490334925153323048890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5971908097528175169187122463288620290864641 : Int) * (2443748779545101925121 : Int) * (2300369034248761177186222584504729346976596007188490334925153323048890625 : Int) = (14593843124889989588407445848447048495816101867225637778728546561 : Int) * 1742602536664275374348283492178130600252409050625 * 1320076716204128560020225 := rfl
  have hBridge15 : (q11EdgeS000G023082F03LogP2 * (q11EdgeS000G023082F03LogY ^ 2)) = N3.frac (14593843124889989588407445848447048495816101867225637778728546561) (2300369034248761177186222584504729346976596007188490334925153323048890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2300369034248761177186222584504729346976596007188490334925153323048890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2300369034248761177186222584504729346976596007188490334925153323048890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14593843124889989588407445848447048495816101867225637778728546561 : Int) * 2300369034248761177186222584504729346976596007188490334925153323048890625 = (14593843124889989588407445848447048495816101867225637778728546561 : Int) * 2300369034248761177186222584504729346976596007188490334925153323048890625 := rfl
  have hBridge19 : (q11EdgeS000G023082F03LogP2 * (q11EdgeS000G023082F03LogY ^ 2)) = q11EdgeS000G023082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F03LogY ^ 2) 2 q11EdgeS000G023082F03LogP2 q11EdgeS000G023082F03LogP3 q11EdgeS000G023082F03LogP2_exact hBridge19
theorem q11EdgeS000G023082F03LogP4_exact : (q11EdgeS000G023082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082F03LogP4 := by
  have hBridge1 : q11EdgeS000G023082F03LogP4 = N3.frac (35663686325322588548284812102633638964323430889872076881078695719360355973079384058881) (3036663600788767200324598094398645265648709452587775762017474339374443116330233578837413812890625) := rfl
  have hBridge2 : q11EdgeS000G023082F03LogP3 = N3.frac (14593843124889989588407445848447048495816101867225637778728546561) (2300369034248761177186222584504729346976596007188490334925153323048890625) := rfl
  have hBridge3 : q11EdgeS000G023082F03LogY = N3.frac (49434287489) (1148945915265) := rfl
  have hInt4 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49434287489 : Int) * (49434287489 : Int) * (1320076716204128560020225 : Int) = (2443748779545101925121 : Int) * 1148945915265 * 1148945915265 := rfl
  have hBridge8 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) = N3.frac (2443748779545101925121) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F03LogY ^ 2) = (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) := pow_two q11EdgeS000G023082F03LogY
  have hBridge10 : (q11EdgeS000G023082F03LogY ^ 2) = N3.frac (2443748779545101925121) (1320076716204128560020225) := hBridge9.trans hBridge8
  have hInt11 : (2300369034248761177186222584504729346976596007188490334925153323048890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3036663600788767200324598094398645265648709452587775762017474339374443116330233578837413812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14593843124889989588407445848447048495816101867225637778728546561 : Int) * (2443748779545101925121 : Int) * (3036663600788767200324598094398645265648709452587775762017474339374443116330233578837413812890625 : Int) = (35663686325322588548284812102633638964323430889872076881078695719360355973079384058881 : Int) * 2300369034248761177186222584504729346976596007188490334925153323048890625 * 1320076716204128560020225 := rfl
  have hBridge15 : (q11EdgeS000G023082F03LogP3 * (q11EdgeS000G023082F03LogY ^ 2)) = N3.frac (35663686325322588548284812102633638964323430889872076881078695719360355973079384058881) (3036663600788767200324598094398645265648709452587775762017474339374443116330233578837413812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3036663600788767200324598094398645265648709452587775762017474339374443116330233578837413812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3036663600788767200324598094398645265648709452587775762017474339374443116330233578837413812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35663686325322588548284812102633638964323430889872076881078695719360355973079384058881 : Int) * 3036663600788767200324598094398645265648709452587775762017474339374443116330233578837413812890625 = (35663686325322588548284812102633638964323430889872076881078695719360355973079384058881 : Int) * 3036663600788767200324598094398645265648709452587775762017474339374443116330233578837413812890625 := rfl
  have hBridge19 : (q11EdgeS000G023082F03LogP3 * (q11EdgeS000G023082F03LogY ^ 2)) = q11EdgeS000G023082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F03LogY ^ 2) 3 q11EdgeS000G023082F03LogP3 q11EdgeS000G023082F03LogP4 q11EdgeS000G023082F03LogP3_exact hBridge19
theorem q11EdgeS000G023082F03LogP5_exact : (q11EdgeS000G023082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082F03LogP5 := by
  have hBridge1 : q11EdgeS000G023082F03LogP5 = N3.frac (87153089931586416618835217429072417643143565231842150159687058116397910985941213655615931357351951917049601) (4008628914345840583587852020577066195341400504297129856581301149117801859854280506916871500993201447068959413115712890625) := rfl
  have hBridge2 : q11EdgeS000G023082F03LogP4 = N3.frac (35663686325322588548284812102633638964323430889872076881078695719360355973079384058881) (3036663600788767200324598094398645265648709452587775762017474339374443116330233578837413812890625) := rfl
  have hBridge3 : q11EdgeS000G023082F03LogY = N3.frac (49434287489) (1148945915265) := rfl
  have hInt4 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49434287489 : Int) * (49434287489 : Int) * (1320076716204128560020225 : Int) = (2443748779545101925121 : Int) * 1148945915265 * 1148945915265 := rfl
  have hBridge8 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) = N3.frac (2443748779545101925121) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F03LogY ^ 2) = (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) := pow_two q11EdgeS000G023082F03LogY
  have hBridge10 : (q11EdgeS000G023082F03LogY ^ 2) = N3.frac (2443748779545101925121) (1320076716204128560020225) := hBridge9.trans hBridge8
  have hInt11 : (3036663600788767200324598094398645265648709452587775762017474339374443116330233578837413812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4008628914345840583587852020577066195341400504297129856581301149117801859854280506916871500993201447068959413115712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35663686325322588548284812102633638964323430889872076881078695719360355973079384058881 : Int) * (2443748779545101925121 : Int) * (4008628914345840583587852020577066195341400504297129856581301149117801859854280506916871500993201447068959413115712890625 : Int) = (87153089931586416618835217429072417643143565231842150159687058116397910985941213655615931357351951917049601 : Int) * 3036663600788767200324598094398645265648709452587775762017474339374443116330233578837413812890625 * 1320076716204128560020225 := rfl
  have hBridge15 : (q11EdgeS000G023082F03LogP4 * (q11EdgeS000G023082F03LogY ^ 2)) = N3.frac (87153089931586416618835217429072417643143565231842150159687058116397910985941213655615931357351951917049601) (4008628914345840583587852020577066195341400504297129856581301149117801859854280506916871500993201447068959413115712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4008628914345840583587852020577066195341400504297129856581301149117801859854280506916871500993201447068959413115712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4008628914345840583587852020577066195341400504297129856581301149117801859854280506916871500993201447068959413115712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87153089931586416618835217429072417643143565231842150159687058116397910985941213655615931357351951917049601 : Int) * 4008628914345840583587852020577066195341400504297129856581301149117801859854280506916871500993201447068959413115712890625 = (87153089931586416618835217429072417643143565231842150159687058116397910985941213655615931357351951917049601 : Int) * 4008628914345840583587852020577066195341400504297129856581301149117801859854280506916871500993201447068959413115712890625 := rfl
  have hBridge19 : (q11EdgeS000G023082F03LogP4 * (q11EdgeS000G023082F03LogY ^ 2)) = q11EdgeS000G023082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F03LogY ^ 2) 4 q11EdgeS000G023082F03LogP4 q11EdgeS000G023082F03LogP5 q11EdgeS000G023082F03LogP4_exact hBridge19
theorem q11EdgeS000G023082F03LogP6_exact : (q11EdgeS000G023082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082F03LogP6 := by
  have hBridge1 : q11EdgeS000G023082F03LogP6 = N3.frac (212980257153898816247215268878996264407270132387620389367530502035286807796202036413188909477288063266446611312917943007544926721) (5291697693730578173783029492927330460317441675149189026427621762890811154140249829871922648353659947028414274890768005619842477366984043212890625) := rfl
  have hBridge2 : q11EdgeS000G023082F03LogP5 = N3.frac (87153089931586416618835217429072417643143565231842150159687058116397910985941213655615931357351951917049601) (4008628914345840583587852020577066195341400504297129856581301149117801859854280506916871500993201447068959413115712890625) := rfl
  have hBridge3 : q11EdgeS000G023082F03LogY = N3.frac (49434287489) (1148945915265) := rfl
  have hInt4 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49434287489 : Int) * (49434287489 : Int) * (1320076716204128560020225 : Int) = (2443748779545101925121 : Int) * 1148945915265 * 1148945915265 := rfl
  have hBridge8 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) = N3.frac (2443748779545101925121) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F03LogY ^ 2) = (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) := pow_two q11EdgeS000G023082F03LogY
  have hBridge10 : (q11EdgeS000G023082F03LogY ^ 2) = N3.frac (2443748779545101925121) (1320076716204128560020225) := hBridge9.trans hBridge8
  have hInt11 : (4008628914345840583587852020577066195341400504297129856581301149117801859854280506916871500993201447068959413115712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5291697693730578173783029492927330460317441675149189026427621762890811154140249829871922648353659947028414274890768005619842477366984043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87153089931586416618835217429072417643143565231842150159687058116397910985941213655615931357351951917049601 : Int) * (2443748779545101925121 : Int) * (5291697693730578173783029492927330460317441675149189026427621762890811154140249829871922648353659947028414274890768005619842477366984043212890625 : Int) = (212980257153898816247215268878996264407270132387620389367530502035286807796202036413188909477288063266446611312917943007544926721 : Int) * 4008628914345840583587852020577066195341400504297129856581301149117801859854280506916871500993201447068959413115712890625 * 1320076716204128560020225 := rfl
  have hBridge15 : (q11EdgeS000G023082F03LogP5 * (q11EdgeS000G023082F03LogY ^ 2)) = N3.frac (212980257153898816247215268878996264407270132387620389367530502035286807796202036413188909477288063266446611312917943007544926721) (5291697693730578173783029492927330460317441675149189026427621762890811154140249829871922648353659947028414274890768005619842477366984043212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5291697693730578173783029492927330460317441675149189026427621762890811154140249829871922648353659947028414274890768005619842477366984043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5291697693730578173783029492927330460317441675149189026427621762890811154140249829871922648353659947028414274890768005619842477366984043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (212980257153898816247215268878996264407270132387620389367530502035286807796202036413188909477288063266446611312917943007544926721 : Int) * 5291697693730578173783029492927330460317441675149189026427621762890811154140249829871922648353659947028414274890768005619842477366984043212890625 = (212980257153898816247215268878996264407270132387620389367530502035286807796202036413188909477288063266446611312917943007544926721 : Int) * 5291697693730578173783029492927330460317441675149189026427621762890811154140249829871922648353659947028414274890768005619842477366984043212890625 := rfl
  have hBridge19 : (q11EdgeS000G023082F03LogP5 * (q11EdgeS000G023082F03LogY ^ 2)) = q11EdgeS000G023082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F03LogY ^ 2) 5 q11EdgeS000G023082F03LogP5 q11EdgeS000G023082F03LogP6 q11EdgeS000G023082F03LogP5_exact hBridge19
def q11EdgeS000G023082F03LogPositive : QI := ⟨((3905290050969 : Rat) / 1099511627776), ((3905290050971 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082F03LogPositive_exact : logPos q11EdgeS000G023082F03LogArgument q11EdgeS000G023082F03LogK = q11EdgeS000G023082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082F03LogArgument q11EdgeS000G023082F03LogK q11EdgeS000G023082F03LogDown q11EdgeS000G023082F03LogUp q11EdgeS000G023082F03LogY q11EdgeS000G023082F03LogH0 q11EdgeS000G023082F03LogP6 q11EdgeS000G023082F03LogPositive
    q11EdgeS000G023082F03LogDown_exact q11EdgeS000G023082F03LogUp_exact q11EdgeS000G023082F03LogY_exact q11EdgeS000G023082F03LogH0_exact q11EdgeS000G023082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F03LogDown = N3.frac (599190101377) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G023082F03LogUp = N3.frac (1198380202755) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082F03LogY = N3.frac (49434287489) (1148945915265) := rfl
  have hBridge7 : q11EdgeS000G023082F03LogH0 = N3.frac (11439078020242757667652290445161137858902888500918741628942394874067038923652083517009170082935331505108869062315553780116) (11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375) := rfl
  have hBridge8 : q11EdgeS000G023082F03LogP6 = N3.frac (212980257153898816247215268878996264407270132387620389367530502035286807796202036413188909477288063266446611312917943007544926721) (5291697693730578173783029492927330460317441675149189026427621762890811154140249829871922648353659947028414274890768005619842477366984043212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (599190101377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599190101376 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1148945915265 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148945915264 rfl
  have hInt15 : (0 : Int) * 1148945915265 ≤ (49434287489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49434287489 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G023082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13134767848341241946308212261238217180080603128883632555586733885727654855499631829413677330680932254525108810535166274827839208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49434287489 : Int) * (11439078020242757667652290445161137858902888500918741628942394874067038923652083517009170082935331505108869062315553780116 : Int) * (13134767848341241946308212261238217180080603128883632555586733885727654855499631829413677330680932254525108810535166274827839208984375 : Int) = (565482671461781444112882441555423477847367308286929314313250511224789952810770218393669535329123150619070905470164941602495035768724 : Int) * 1148945915265 * 11432015792764063886528318725349411001529179215958481442842969943780397896621466630837003910239870793492958326292958984375 := rfl
  have hBridge21 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogH0) = N3.frac (565482671461781444112882441555423477847367308286929314313250511224789952810770218393669535329123150619070905470164941602495035768724) (13134767848341241946308212261238217180080603128883632555586733885727654855499631829413677330680932254525108810535166274827839208984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (13134767848341241946308212261238217180080603128883632555586733885727654855499631829413677330680932254525108810535166274827839208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13134767848341241946308212261238217180080603128883632555586733885727654855499631829413677330680932254525108810535166274827839208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (565482671461781444112882441555423477847367308286929314313250511224789952810770218393669535329123150619070905470164941602495035768724 : Int) * (13134767848341241946308212261238217180080603128883632555586733885727654855499631829413677330680932254525108810535166274827839208984375 : Int) = (1130965342923562888225764883110846955694734616573858628626501022449579905621540436787339070658246301238141810940329883204990071537448 : Int) * 1 * 13134767848341241946308212261238217180080603128883632555586733885727654855499631829413677330680932254525108810535166274827839208984375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogH0)) = N3.frac (1130965342923562888225764883110846955694734616573858628626501022449579905621540436787339070658246301238141810940329883204990071537448) (13134767848341241946308212261238217180080603128883632555586733885727654855499631829413677330680932254525108810535166274827839208984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5291697693730578173783029492927330460317441675149189026427621762890811154140249829871922648353659947028414274890768005619842477366984043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6079874450028968792194775048275880539862536787897539791391378159641815833751940334957956704937978573251132856025964754115668578803534528821884930386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49434287489 : Int) * (212980257153898816247215268878996264407270132387620389367530502035286807796202036413188909477288063266446611312917943007544926721 : Int) * (6079874450028968792194775048275880539862536787897539791391378159641815833751940334957956704937978573251132856025964754115668578803534528821884930386962890625 : Int) = (10528527261626982999581623697434736088466049906132716312592621719588867679166537990376826942366654835581542191112625334101493203609352093569 : Int) * 1148945915265 * 5291697693730578173783029492927330460317441675149189026427621762890811154140249829871922648353659947028414274890768005619842477366984043212890625 := rfl
  have hBridge31 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogP6) = N3.frac (10528527261626982999581623697434736088466049906132716312592621719588867679166537990376826942366654835581542191112625334101493203609352093569) (6079874450028968792194775048275880539862536787897539791391378159641815833751940334957956704937978573251132856025964754115668578803534528821884930386962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1148945915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49434287489 : Int) * (49434287489 : Int) * (1320076716204128560020225 : Int) = (2443748779545101925121 : Int) * 1148945915265 * 1148945915265 := rfl
  have hBridge36 : (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) = N3.frac (2443748779545101925121) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G023082F03LogY ^ 2) = (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogY) := pow_two q11EdgeS000G023082F03LogY
  have hBridge38 : (q11EdgeS000G023082F03LogY ^ 2) = N3.frac (2443748779545101925121) (1320076716204128560020225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1320076716204128560020225 - (2443748779545101925121 : Int) * 1) * (1320076716204128560020225 : Int) = (1317632967424583458095104 : Int) * 1 * 1320076716204128560020225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G023082F03LogY ^ 2)) = N3.frac (1317632967424583458095104) (1320076716204128560020225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6079874450028968792194775048275880539862536787897539791391378159641815833751940334957956704937978573251132856025964754115668578803534528821884930386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1320076716204128560020225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6068619281609841673111812352340701944103081795225001021085686804860230955912454530574132562451272936750185742994807948772590200124433953472485785600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317632967424583458095104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10528527261626982999581623697434736088466049906132716312592621719588867679166537990376826942366654835581542191112625334101493203609352093569 : Int) * 1320076716204128560020225 * (6068619281609841673111812352340701944103081795225001021085686804860230955912454530574132562451272936750185742994807948772590200124433953472485785600000000000 : Int) = (10528527261626982999581623697434736088466049906132716312592621719588867679166537990376826942366654835581542191112625334101493203609352093569 : Int) * 6079874450028968792194775048275880539862536787897539791391378159641815833751940334957956704937978573251132856025964754115668578803534528821884930386962890625 * (1317632967424583458095104 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogP6) / ((1 : Rat) - (q11EdgeS000G023082F03LogY ^ 2))) = N3.frac (10528527261626982999581623697434736088466049906132716312592621719588867679166537990376826942366654835581542191112625334101493203609352093569) (6068619281609841673111812352340701944103081795225001021085686804860230955912454530574132562451272936750185742994807948772590200124433953472485785600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6068619281609841673111812352340701944103081795225001021085686804860230955912454530574132562451272936750185742994807948772590200124433953472485785600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3034309640804920836555906176170350972051540897612500510542843402430115477956227265287066281225636468375092871497403974386295100062216976736242892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10528527261626982999581623697434736088466049906132716312592621719588867679166537990376826942366654835581542191112625334101493203609352093569 : Int) * (3034309640804920836555906176170350972051540897612500510542843402430115477956227265287066281225636468375092871497403974386295100062216976736242892800000000000 : Int) = (10528527261626982999581623697434736088466049906132716312592621719588867679166537990376826942366654835581542191112625334101493203609352093569 : Int) * 1 * 6068619281609841673111812352340701944103081795225001021085686804860230955912454530574132562451272936750185742994807948772590200124433953472485785600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogP6) / ((1 : Rat) - (q11EdgeS000G023082F03LogY ^ 2)))) = N3.frac (10528527261626982999581623697434736088466049906132716312592621719588867679166537990376826942366654835581542191112625334101493203609352093569) (3034309640804920836555906176170350972051540897612500510542843402430115477956227265287066281225636468375092871497403974386295100062216976736242892800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G023082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G023082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G023082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G023082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198380202755 : Int) * 549755813888 - (599190101377 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G023082F03LogUp - q11EdgeS000G023082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198380202754 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599190101377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1198380202754 : Int) = (1 : Int) * 1099511627776 * (599190101377 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G023082F03LogUp - q11EdgeS000G023082F03LogDown) / q11EdgeS000G023082F03LogDown) = N3.frac (1) (1198380202754) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (13134767848341241946308212261238217180080603128883632555586733885727654855499631829413677330680932254525108810535166274827839208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3034309640804920836555906176170350972051540897612500510542843402430115477956227265287066281225636468375092871497403974386295100062216976736242892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (33377406048854129202114967937873860692566949873737505615971277426731270257518499918157729093482001152126021586471443718249246100684386744098671820800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1130965342923562888225764883110846955694734616573858628626501022449579905621540436787339070658246301238141810940329883204990071537448 : Int) * 3034309640804920836555906176170350972051540897612500510542843402430115477956227265287066281225636468375092871497403974386295100062216976736242892800000000000 - (10528527261626982999581623697434736088466049906132716312592621719588867679166537990376826942366654835581542191112625334101493203609352093569 : Int) * 13134767848341241946308212261238217180080603128883632555586733885727654855499631829413677330680932254525108810535166274827839208984375) * (33377406048854129202114967937873860692566949873737505615971277426731270257518499918157729093482001152126021586471443718249246100684386744098671820800000000000 : Int) = (2873951783069276067794882037309758836793568087396519023636125577389218308763490354261219859931960203005753474649527252755066274509354511542051292487441204597 : Int) * 13134767848341241946308212261238217180080603128883632555586733885727654855499631829413677330680932254525108810535166274827839208984375 * 3034309640804920836555906176170350972051540897612500510542843402430115477956227265287066281225636468375092871497403974386295100062216976736242892800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogP6) / ((1 : Rat) - (q11EdgeS000G023082F03LogY ^ 2))))) = N3.frac (2873951783069276067794882037309758836793568087396519023636125577389218308763490354261219859931960203005753474649527252755066274509354511542051292487441204597) (33377406048854129202114967937873860692566949873737505615971277426731270257518499918157729093482001152126021586471443718249246100684386744098671820800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G023082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (33377406048854129202114967937873860692566949873737505615971277426731270257518499918157729093482001152126021586471443718249246100684386744098671820800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (65190246189168221097880796753659884165169823972143565656193901224084512221715820152651814635707033500246135911077038512205558790399192859567718400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2873951783069276067794882037309758836793568087396519023636125577389218308763490354261219859931960203005753474649527252755066274509354511542051292487441204597 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 33377406048854129202114967937873860692566949873737505615971277426731270257518499918157729093482001152126021586471443718249246100684386744098671820800000000000) * (65190246189168221097880796753659884165169823972143565656193901224084512221715820152651814635707033500246135911077038512205558790399192859567718400000000000000000000 : Int) = (231545363806460537684795793591464790575235891037866860758884332902217698967434655841886234332147620252088824367766293544903969734052975794770370544098609144492136489 : Int) * 33377406048854129202114967937873860692566949873737505615971277426731270257518499918157729093482001152126021586471443718249246100684386744098671820800000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogP6) / ((1 : Rat) - (q11EdgeS000G023082F03LogY ^ 2))))) + ((q11EdgeS000G023082F03LogK : Rat) * L2.lo)) = N3.frac (231545363806460537684795793591464790575235891037866860758884332902217698967434655841886234332147620252088824367766293544903969734052975794770370544098609144492136489) (65190246189168221097880796753659884165169823972143565656193901224084512221715820152651814635707033500246135911077038512205558790399192859567718400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (13134767848341241946308212261238217180080603128883632555586733885727654855499631829413677330680932254525108810535166274827839208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3034309640804920836555906176170350972051540897612500510542843402430115477956227265287066281225636468375092871497403974386295100062216976736242892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6675481209770825840422993587574772138513389974747501123194255485346254051503699983631545818696400230425204317294288743649849220136877348819734364160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1130965342923562888225764883110846955694734616573858628626501022449579905621540436787339070658246301238141810940329883204990071537448 : Int) * 3034309640804920836555906176170350972051540897612500510542843402430115477956227265287066281225636468375092871497403974386295100062216976736242892800000000000 + (10528527261626982999581623697434736088466049906132716312592621719588867679166537990376826942366654835581542191112625334101493203609352093569 : Int) * 13134767848341241946308212261238217180080603128883632555586733885727654855499631829413677330680932254525108810535166274827839208984375) * (6675481209770825840422993587574772138513389974747501123194255485346254051503699983631545818696400230425204317294288743649849220136877348819734364160000000000 : Int) = (574790356613855259884496358620676965517857886192142593977844702461795437160233637043261760319159198259189241343186727109798895797422372354980354378637452623 : Int) * 13134767848341241946308212261238217180080603128883632555586733885727654855499631829413677330680932254525108810535166274827839208984375 * 3034309640804920836555906176170350972051540897612500510542843402430115477956227265287066281225636468375092871497403974386295100062216976736242892800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogP6) / ((1 : Rat) - (q11EdgeS000G023082F03LogY ^ 2))))) = N3.frac (574790356613855259884496358620676965517857886192142593977844702461795437160233637043261760319159198259189241343186727109798895797422372354980354378637452623) (6675481209770825840422993587574772138513389974747501123194255485346254051503699983631545818696400230425204317294288743649849220136877348819734364160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6675481209770825840422993587574772138513389974747501123194255485346254051503699983631545818696400230425204317294288743649849220136877348819734364160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198380202754 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6675481209770825840422993587574772138513389974747501123194255485346254051503699983631545818696400230425204317294288743649849220136877348819734364160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((574790356613855259884496358620676965517857886192142593977844702461795437160233637043261760319159198259189241343186727109798895797422372354980354378637452623 : Int) * 1198380202754 + (1 : Int) * 6675481209770825840422993587574772138513389974747501123194255485346254051503699983631545818696400230425204317294288743649849220136877348819734364160000000000) * (6675481209770825840422993587574772138513389974747501123194255485346254051503699983631545818696400230425204317294288743649849220136877348819734364160000000000 : Int) = (574790356619425680018632327148037928477044528418802695073077736775048008411534912569526285704591169604524178573769130911422411167568414396358105418637452623 : Int) * 6675481209770825840422993587574772138513389974747501123194255485346254051503699983631545818696400230425204317294288743649849220136877348819734364160000000000 * 1198380202754 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogP6) / ((1 : Rat) - (q11EdgeS000G023082F03LogY ^ 2))))) + ((q11EdgeS000G023082F03LogUp - q11EdgeS000G023082F03LogDown) / q11EdgeS000G023082F03LogDown)) = N3.frac (574790356619425680018632327148037928477044528418802695073077736775048008411534912569526285704591169604524178573769130911422411167568414396358105418637452623) (6675481209770825840422993587574772138513389974747501123194255485346254051503699983631545818696400230425204317294288743649849220136877348819734364160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G023082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6675481209770825840422993587574772138513389974747501123194255485346254051503699983631545818696400230425204317294288743649849220136877348819734364160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (65190246189168221097880796753659884165169823972143565656193901224084512221715820152651814635707033500246135911077038512205558790399192859567718400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((574790356619425680018632327148037928477044528418802695073077736775048008411534912569526285704591169604524178573769130911422411167568414396358105418637452623 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6675481209770825840422993587574772138513389974747501123194255485346254051503699983631545818696400230425204317294288743649849220136877348819734364160000000000) * (65190246189168221097880796753659884165169823972143565656193901224084512221715820152651814635707033500246135911077038512205558790399192859567718400000000000000000000 : Int) = (231545363806514936771641822163095066847896495323778704030743899026933927993555828880401991988160487722025652617154434965924821080265563253815264030639952879332943831 : Int) * 6675481209770825840422993587574772138513389974747501123194255485346254051503699983631545818696400230425204317294288743649849220136877348819734364160000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogP6) / ((1 : Rat) - (q11EdgeS000G023082F03LogY ^ 2))))) + ((q11EdgeS000G023082F03LogUp - q11EdgeS000G023082F03LogDown) / q11EdgeS000G023082F03LogDown)) + ((q11EdgeS000G023082F03LogK : Rat) * L2.hi)) = N3.frac (231545363806514936771641822163095066847896495323778704030743899026933927993555828880401991988160487722025652617154434965924821080265563253815264030639952879332943831) (65190246189168221097880796753659884165169823972143565656193901224084512221715820152651814635707033500246135911077038512205558790399192859567718400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (65190246189168221097880796753659884165169823972143565656193901224084512221715820152651814635707033500246135911077038512205558790399192859567718400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905290050969 : Int) * 65190246189168221097880796753659884165169823972143565656193901224084512221715820152651814635707033500246135911077038512205558790399192859567718400000000000000000000 ≤ (231545363806460537684795793591464790575235891037866860758884332902217698967434655841886234332147620252088824367766293544903969734052975794770370544098609144492136489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49121027860055525922422256881860075509458570105173081069300207293154147043438653555945163770864158525542497686782494729635363527021575433505401518147775852355518464 rfl
  have hInt114 : (231545363806460537684795793591464790575235891037866860758884332902217698967434655841886234332147620252088824367766293544903969734052975794770370544098609144492136489 : Int) * 1099511627776 < ((3905290050969 : Int)+1) * 65190246189168221097880796753659884165169823972143565656193901224084512221715820152651814635707033500246135911077038512205558790399192859567718400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16069218329112695175458539871799808655711253866970484586893693930930365178277166596706650864842874974703638224294543782570195263377617426062316881852224147644481535 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogP6) / ((1 : Rat) - (q11EdgeS000G023082F03LogY ^ 2))))) + ((q11EdgeS000G023082F03LogK : Rat) * L2.lo))) = N3.frac (3905290050969) 1099511627776 := root129_rdn_cert (3905290050969 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (65190246189168221097880796753659884165169823972143565656193901224084512221715820152651814635707033500246135911077038512205558790399192859567718400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905290050971 : Int)-1) * 65190246189168221097880796753659884165169823972143565656193901224084512221715820152651814635707033500246135911077038512205558790399192859567718400000000000000000000 < (231545363806514936771641822163095066847896495323778704030743899026933927993555828880401991988160487722025652617154434965924821080265563253815264030639952879332943831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43743210198492169498750738725851216135021646411934759676955508663979825818747476791935535006757897400592211633631463528952774371836954221550481335303180684787449855 rfl
  have hInt118 : (231545363806514936771641822163095066847896495323778704030743899026933927993555828880401991988160487722025652617154434965924821080265563253815264030639952879332943831 : Int) * 1099511627776 ≤ (3905290050971 : Int) * 65190246189168221097880796753659884165169823972143565656193901224084512221715820152651814635707033500246135911077038512205558790399192859567718400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21447035990676051599130058027808668030148177560208805979238392560104686402968343360716279628949136099653924277445574983252784418562238638017237064696819315212550144 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogP6) / ((1 : Rat) - (q11EdgeS000G023082F03LogY ^ 2))))) + ((q11EdgeS000G023082F03LogUp - q11EdgeS000G023082F03LogDown) / q11EdgeS000G023082F03LogDown)) + ((q11EdgeS000G023082F03LogK : Rat) * L2.hi))) = N3.frac (3905290050971) 1099511627776 := root129_rup_cert (3905290050971 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G023082F03LogPositive.lo = N3.frac (3905290050969) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G023082F03LogPositive.hi = N3.frac (3905290050971) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905290050969 : Int) * 1099511627776 = (3905290050969 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogP6) / ((1 : Rat) - (q11EdgeS000G023082F03LogY ^ 2))))) + ((q11EdgeS000G023082F03LogK : Rat) * L2.lo))) = q11EdgeS000G023082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905290050971 : Int) * 1099511627776 = (3905290050971 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082F03LogY * q11EdgeS000G023082F03LogP6) / ((1 : Rat) - (q11EdgeS000G023082F03LogY ^ 2))))) + ((q11EdgeS000G023082F03LogUp - q11EdgeS000G023082F03LogDown) / q11EdgeS000G023082F03LogDown)) + ((q11EdgeS000G023082F03LogK : Rat) * L2.hi))) = q11EdgeS000G023082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G023082F03LogValue : QI := ⟨((3905290050969 : Rat) / 1099511627776), ((3905290050971 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082F03LogValue_exact : logI q11EdgeS000G023082F03LogArgument = q11EdgeS000G023082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082F03LogArgument q11EdgeS000G023082F03LogK q11EdgeS000G023082F03LogPositive q11EdgeS000G023082F03LogValue q11EdgeS000G023082F03LogK_exact q11EdgeS000G023082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F03LogArgument = N3.frac (54531444410625726305036975993786413061660361) (1563515617557413544393917181292284025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563515617557413544393917181292284025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563515617557413544393917181292284024999999 rfl
  have hInt7 : (0 : Int) * 1563515617557413544393917181292284025000000 < (54531444410625726305036975993786413061660361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54531444410625726305036975993786413061660360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082F03LogPositive.lo = N3.frac (3905290050969) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G023082F03LogPositive.hi = N3.frac (3905290050971) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G023082F03LogValue.lo = N3.frac (3905290050969) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G023082F03LogValue.hi = N3.frac (3905290050971) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3905290050969 : Int) * 1099511627776 = (3905290050969 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G023082F03LogPositive.lo = q11EdgeS000G023082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905290050971 : Int) * 1099511627776 = (3905290050971 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G023082F03LogPositive.hi = q11EdgeS000G023082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082F03AtanMagnitude : Rat := ((2461453541737823143327 : Rat) / 17200023975000000000)
def q11EdgeS000G023082F03AtanReduced : Rat := ((17200023975000000000 : Rat) / 2461453541737823143327)
def q11EdgeS000G023082F03AtanRatio : Rat := ((17200023975000000000 : Rat) / 2461453541737823143327)
def q11EdgeS000G023082F03AtanDown : Rat := ((7683113265 : Rat) / 1099511627776)
def q11EdgeS000G023082F03AtanUp : Rat := ((3841556633 : Rat) / 549755813888)
def q11EdgeS000G023082F03AtanIndex : Nat := 0
theorem q11EdgeS000G023082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082F03AtanArgument = q11EdgeS000G023082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082F03AtanArgument = N3.frac (2461453541737823143327) (17200023975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17200023975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17200023974999999999 rfl
  have hInt5 : (0 : Int) * 17200023975000000000 ≤ (2461453541737823143327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2461453541737823143327 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082F03AtanMagnitude = N3.frac (2461453541737823143327) (17200023975000000000) := rfl
  have hInt8 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2461453541737823143327 : Int) * 17200023975000000000 = (2461453541737823143327 : Int) * 17200023975000000000 := rfl
  have hBridge11 : q11EdgeS000G023082F03AtanArgument = q11EdgeS000G023082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082F03AtanMagnitude = q11EdgeS000G023082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G023082F03AtanMagnitude = N3.frac (2461453541737823143327) (17200023975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17200023975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17200023974999999999 rfl
  have hInt5 : (1 : Int) * 17200023975000000000 < (2461453541737823143327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2444253517762823143326 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2461453541737823143327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2461453541737823143327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 17200023975000000000 * (2461453541737823143327 : Int) = (17200023975000000000 : Int) * 1 * (2461453541737823143327 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082F03AtanMagnitude) = N3.frac (17200023975000000000) (2461453541737823143327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082F03AtanReduced = N3.frac (17200023975000000000) (2461453541737823143327) := rfl
  have hInt14 : (2461453541737823143327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2461453541737823143327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (17200023975000000000 : Int) * 2461453541737823143327 = (17200023975000000000 : Int) * 2461453541737823143327 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082F03AtanMagnitude) = q11EdgeS000G023082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082F03AtanIndex_exact : atIdx q11EdgeS000G023082F03AtanReduced = q11EdgeS000G023082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G023082F03AtanReduced = N3.frac (17200023975000000000) (2461453541737823143327) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2461453541737823143327 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2461453541737823143326 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (17200023975000000000 : Int) * 8 < (1 : Int) * 2461453541737823143327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2323853349937823143326 rfl
  have hBridge13 : q11EdgeS000G023082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082F03AtanIndex]
theorem q11EdgeS000G023082F03AtanRatio_exact : (q11EdgeS000G023082F03AtanReduced - (q11EdgeS000G023082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082F03AtanReduced * ((q11EdgeS000G023082F03AtanIndex : Rat) / 4)) = q11EdgeS000G023082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G023082F03AtanReduced = N3.frac (17200023975000000000) (2461453541737823143327) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2461453541737823143327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2461453541737823143327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((17200023975000000000 : Int) * 1 - (0 : Int) * 2461453541737823143327) * (2461453541737823143327 : Int) = (17200023975000000000 : Int) * 2461453541737823143327 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082F03AtanReduced - ((q11EdgeS000G023082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (17200023975000000000) (2461453541737823143327) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2461453541737823143327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17200023975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2461453541737823143327 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082F03AtanReduced * ((q11EdgeS000G023082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082F03AtanReduced * ((q11EdgeS000G023082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2461453541737823143327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2461453541737823143327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17200023975000000000 : Int) * 1 * (2461453541737823143327 : Int) = (17200023975000000000 : Int) * 2461453541737823143327 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082F03AtanReduced - ((q11EdgeS000G023082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082F03AtanReduced * ((q11EdgeS000G023082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (17200023975000000000) (2461453541737823143327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082F03AtanRatio = N3.frac (17200023975000000000) (2461453541737823143327) := rfl
  have hInt35 : (2461453541737823143327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2461453541737823143327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (17200023975000000000 : Int) * 2461453541737823143327 = (17200023975000000000 : Int) * 2461453541737823143327 := rfl
  have hBridge38 : ((q11EdgeS000G023082F03AtanReduced - ((q11EdgeS000G023082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082F03AtanReduced * ((q11EdgeS000G023082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082F03AtanDown_exact : rdn q11EdgeS000G023082F03AtanRatio = q11EdgeS000G023082F03AtanDown := by
  have hBridge1 : q11EdgeS000G023082F03AtanRatio = N3.frac (17200023975000000000) (2461453541737823143327) := rfl
  have hInt2 : 0 < (2461453541737823143327 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7683113265 : Int) * 2461453541737823143327 ≤ (17200023975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 831375784880330067345 rfl
  have hInt4 : (17200023975000000000 : Int) * 1099511627776 < ((7683113265 : Int)+1) * 2461453541737823143327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1630077756857493075981 rfl
  have hBridge5 : (rdn q11EdgeS000G023082F03AtanRatio) = N3.frac (7683113265) 1099511627776 := root129_rdn_cert (7683113265 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082F03AtanDown = N3.frac (7683113265) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7683113265 : Int) * 1099511627776 = (7683113265 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082F03AtanRatio) = q11EdgeS000G023082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082F03AtanUp_exact : rup q11EdgeS000G023082F03AtanRatio = q11EdgeS000G023082F03AtanUp := by
  have hBridge1 : q11EdgeS000G023082F03AtanRatio = N3.frac (17200023975000000000) (2461453541737823143327) := rfl
  have hInt2 : 0 < (2461453541737823143327 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7683113266 : Int)-1) * 2461453541737823143327 < (17200023975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 831375784880330067344 rfl
  have hInt4 : (17200023975000000000 : Int) * 1099511627776 ≤ (7683113266 : Int) * 2461453541737823143327 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1630077756857493075982 rfl
  have hBridge5 : (rup q11EdgeS000G023082F03AtanRatio) = N3.frac (7683113266) 1099511627776 := root129_rup_cert (7683113266 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082F03AtanUp = N3.frac (3841556633) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7683113266 : Int) * 549755813888 = (3841556633 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082F03AtanRatio) = q11EdgeS000G023082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082F03AtanH0 : Rat := ((198830004453844837668979161971366397144739185680777992901392762265255620519507298934474761635116996977745641079415300553177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS000G023082F03AtanH1 : Rat := ((164466183394654614279875171721572946294022439541001541661990438642115091998475731650074770786775957 : Rat) / (231 * 2 ^ 320))
def q11EdgeS000G023082F03AtanH2 : Rat := ((136042479165399336872741291924386999655733905303724734780682178693833322877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G023082F03AtanH3 : Rat := ((16075907483479089976351261904949190699475310058311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G023082F03AtanH4 : Rat := ((13297652743695935551125911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G023082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082F03AtanP1 : Rat := ((59030229442818960225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G023082F03AtanP2 : Rat := ((3484567988071850451335914584750132050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G023082F03AtanP3 : Rat := ((205694847844983373907409413314506861347099459214209561390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G023082F03AtanP4 : Rat := ((12142214063495103709302122080802420874697728813541775811774225723374867562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G023082F03AtanP5 : Rat := ((716757682111939118765127650547429768194728683039752611617285505318427032361412827799431357900390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G023082F03AtanP6 : Rat := ((42310370429970861340853645056123366782761752750907543516763267554922088742154175991351253944762186534913940683837890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G023082F03AtanH6_exact : hsum (-q11EdgeS000G023082F03AtanDown ^ 2) 6 0 = q11EdgeS000G023082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G023082F03AtanDown = N3.frac (7683113265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7683113265 : Int) * (7683113265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59030229442818960225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F03AtanDown ^ 2) = (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) := pow_two q11EdgeS000G023082F03AtanDown
  have hBridge8 : (q11EdgeS000G023082F03AtanDown ^ 2) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F03AtanDown ^ 2)) = N3.frac (-59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082F03AtanH5_exact : hsum (-q11EdgeS000G023082F03AtanDown ^ 2) 5 1 = q11EdgeS000G023082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G023082F03AtanDown = N3.frac (7683113265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7683113265 : Int) * (7683113265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59030229442818960225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F03AtanDown ^ 2) = (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) := pow_two q11EdgeS000G023082F03AtanDown
  have hBridge8 : (q11EdgeS000G023082F03AtanDown ^ 2) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F03AtanDown ^ 2)) = N3.frac (-59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-59030229442818960225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH6)) = q11EdgeS000G023082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F03AtanDown ^ 2) 5 0 q11EdgeS000G023082F03AtanH6 q11EdgeS000G023082F03AtanH5 q11EdgeS000G023082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_08dd8bb0758e4d09 : q11EdgeS000G023082F03AtanH4 = N3.frac (13297652743695935551125911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F03AtanH4_exact : hsum (-q11EdgeS000G023082F03AtanDown ^ 2) 4 2 = q11EdgeS000G023082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G023082F03AtanDown = N3.frac (7683113265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7683113265 : Int) * (7683113265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59030229442818960225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F03AtanDown ^ 2) = (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) := pow_two q11EdgeS000G023082F03AtanDown
  have hBridge8 : (q11EdgeS000G023082F03AtanDown ^ 2) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F03AtanDown ^ 2)) = N3.frac (-59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F03AtanH4 = N3.frac (13297652743695935551125911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_08dd8bb0758e4d09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-59030229442818960225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-59030229442818960225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH5) = N3.frac (-59030229442818960225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-59030229442818960225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297652743695935551125911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH5)) = N3.frac (13297652743695935551125911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297652743695935551125911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297652743695935551125911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH5)) = q11EdgeS000G023082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F03AtanDown ^ 2) 4 1 q11EdgeS000G023082F03AtanH5 q11EdgeS000G023082F03AtanH4 q11EdgeS000G023082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7d0b4e273236ed60 : q11EdgeS000G023082F03AtanH3 = N3.frac (16075907483479089976351261904949190699475310058311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F03AtanH3_exact : hsum (-q11EdgeS000G023082F03AtanDown ^ 2) 3 3 = q11EdgeS000G023082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G023082F03AtanDown = N3.frac (7683113265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7683113265 : Int) * (7683113265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59030229442818960225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F03AtanDown ^ 2) = (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) := pow_two q11EdgeS000G023082F03AtanDown
  have hBridge8 : (q11EdgeS000G023082F03AtanDown ^ 2) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F03AtanDown ^ 2)) = N3.frac (-59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F03AtanH3 = N3.frac (16075907483479089976351261904949190699475310058311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7d0b4e273236ed60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F03AtanH4 = N3.frac (13297652743695935551125911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_08dd8bb0758e4d09
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-59030229442818960225 : Int) * (13297652743695935551125911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-87218165834589127038750704274645248563987775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH4) = N3.frac (-87218165834589127038750704274645248563987775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-87218165834589127038750704274645248563987775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075907483479089976351261904949190699475310058311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH4)) = N3.frac (16075907483479089976351261904949190699475310058311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075907483479089976351261904949190699475310058311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075907483479089976351261904949190699475310058311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH4)) = q11EdgeS000G023082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F03AtanDown ^ 2) 3 2 q11EdgeS000G023082F03AtanH4 q11EdgeS000G023082F03AtanH3 q11EdgeS000G023082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_913c8bd85345eb03 : q11EdgeS000G023082F03AtanH2 = N3.frac (136042479165399336872741291924386999655733905303724734780682178693833322877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F03AtanH2_exact : hsum (-q11EdgeS000G023082F03AtanDown ^ 2) 2 4 = q11EdgeS000G023082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G023082F03AtanDown = N3.frac (7683113265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7683113265 : Int) * (7683113265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59030229442818960225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F03AtanDown ^ 2) = (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) := pow_two q11EdgeS000G023082F03AtanDown
  have hBridge8 : (q11EdgeS000G023082F03AtanDown ^ 2) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F03AtanDown ^ 2)) = N3.frac (-59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F03AtanH2 = N3.frac (136042479165399336872741291924386999655733905303724734780682178693833322877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_913c8bd85345eb03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F03AtanH3 = N3.frac (16075907483479089976351261904949190699475310058311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7d0b4e273236ed60
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-59030229442818960225 : Int) * (16075907483479089976351261904949190699475310058311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-948964507251301034523126563545212596470951139584998936299761139679975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH3) = N3.frac (-948964507251301034523126563545212596470951139584998936299761139679975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-948964507251301034523126563545212596470951139584998936299761139679975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136042479165399336872741291924386999655733905303724734780682178693833322877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH3)) = N3.frac (136042479165399336872741291924386999655733905303724734780682178693833322877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136042479165399336872741291924386999655733905303724734780682178693833322877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136042479165399336872741291924386999655733905303724734780682178693833322877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH3)) = q11EdgeS000G023082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F03AtanDown ^ 2) 2 3 q11EdgeS000G023082F03AtanH3 q11EdgeS000G023082F03AtanH2 q11EdgeS000G023082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b8b28d6429155a47 : q11EdgeS000G023082F03AtanH1 = N3.frac (164466183394654614279875171721572946294022439541001541661990438642115091998475731650074770786775957) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F03AtanH1_exact : hsum (-q11EdgeS000G023082F03AtanDown ^ 2) 1 5 = q11EdgeS000G023082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G023082F03AtanDown = N3.frac (7683113265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7683113265 : Int) * (7683113265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59030229442818960225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F03AtanDown ^ 2) = (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) := pow_two q11EdgeS000G023082F03AtanDown
  have hBridge8 : (q11EdgeS000G023082F03AtanDown ^ 2) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F03AtanDown ^ 2)) = N3.frac (-59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F03AtanH1 = N3.frac (164466183394654614279875171721572946294022439541001541661990438642115091998475731650074770786775957) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b8b28d6429155a47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F03AtanH2 = N3.frac (136042479165399336872741291924386999655733905303724734780682178693833322877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_913c8bd85345eb03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-59030229442818960225 : Int) * (136042479165399336872741291924386999655733905303724734780682178693833322877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-1606123751820688180499884494188843461936226820240541310588386731942295544530233897769969113465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH2) = N3.frac (-1606123751820688180499884494188843461936226820240541310588386731942295544530233897769969113465) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-1606123751820688180499884494188843461936226820240541310588386731942295544530233897769969113465 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164466183394654614279875171721572946294022439541001541661990438642115091998475731650074770786775957 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH2)) = N3.frac (164466183394654614279875171721572946294022439541001541661990438642115091998475731650074770786775957) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164466183394654614279875171721572946294022439541001541661990438642115091998475731650074770786775957 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164466183394654614279875171721572946294022439541001541661990438642115091998475731650074770786775957 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH2)) = q11EdgeS000G023082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F03AtanDown ^ 2) 1 4 q11EdgeS000G023082F03AtanH2 q11EdgeS000G023082F03AtanH1 q11EdgeS000G023082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7076784ddaa72049 : q11EdgeS000G023082F03AtanH0 = N3.frac (198830004453844837668979161971366397144739185680777992901392762265255620519507298934474761635116996977745641079415300553177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F03AtanH0_exact : hsum (-q11EdgeS000G023082F03AtanDown ^ 2) 0 6 = q11EdgeS000G023082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G023082F03AtanDown = N3.frac (7683113265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7683113265 : Int) * (7683113265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59030229442818960225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F03AtanDown ^ 2) = (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) := pow_two q11EdgeS000G023082F03AtanDown
  have hBridge8 : (q11EdgeS000G023082F03AtanDown ^ 2) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F03AtanDown ^ 2)) = N3.frac (-59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F03AtanH0 = N3.frac (198830004453844837668979161971366397144739185680777992901392762265255620519507298934474761635116996977745641079415300553177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7076784ddaa72049
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F03AtanH1 = N3.frac (164466183394654614279875171721572946294022439541001541661990438642115091998475731650074770786775957) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b8b28d6429155a47
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-59030229442818960225 : Int) * (164466183394654614279875171721572946294022439541001541661990438642115091998475731650074770786775957 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-3236158847123734526614272865517178648160367072217586568008188374246375789473052007930567453616042818903162486256436775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH1) = N3.frac (-3236158847123734526614272865517178648160367072217586568008188374246375789473052007930567453616042818903162486256436775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-3236158847123734526614272865517178648160367072217586568008188374246375789473052007930567453616042818903162486256436775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198830004453844837668979161971366397144739185680777992901392762265255620519507298934474761635116996977745641079415300553177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH1)) = N3.frac (198830004453844837668979161971366397144739185680777992901392762265255620519507298934474761635116996977745641079415300553177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198830004453844837668979161971366397144739185680777992901392762265255620519507298934474761635116996977745641079415300553177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198830004453844837668979161971366397144739185680777992901392762265255620519507298934474761635116996977745641079415300553177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082F03AtanDown ^ 2)) * q11EdgeS000G023082F03AtanH1)) = q11EdgeS000G023082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F03AtanDown ^ 2) 0 5 q11EdgeS000G023082F03AtanH1 q11EdgeS000G023082F03AtanH0 q11EdgeS000G023082F03AtanH1_exact hBridge33
theorem q11EdgeS000G023082F03AtanP0_exact : (q11EdgeS000G023082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G023082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_31023fe4e6b8f7db : q11EdgeS000G023082F03AtanP1 = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F03AtanP1_exact : (q11EdgeS000G023082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G023082F03AtanP1 = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31023fe4e6b8f7db
  have hBridge2 : q11EdgeS000G023082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082F03AtanDown = N3.frac (7683113265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7683113265 : Int) * (7683113265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59030229442818960225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F03AtanDown ^ 2) = (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) := pow_two q11EdgeS000G023082F03AtanDown
  have hBridge10 : (q11EdgeS000G023082F03AtanDown ^ 2) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (59030229442818960225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59030229442818960225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F03AtanP0 * (q11EdgeS000G023082F03AtanDown ^ 2)) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59030229442818960225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (59030229442818960225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F03AtanP0 * (q11EdgeS000G023082F03AtanDown ^ 2)) = q11EdgeS000G023082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F03AtanDown ^ 2) 0 q11EdgeS000G023082F03AtanP0 q11EdgeS000G023082F03AtanP1 q11EdgeS000G023082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b576e73005b04ed6 : q11EdgeS000G023082F03AtanP2 = N3.frac (3484567988071850451335914584750132050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F03AtanP2_exact : (q11EdgeS000G023082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G023082F03AtanP2 = N3.frac (3484567988071850451335914584750132050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b576e73005b04ed6
  have hBridge2 : q11EdgeS000G023082F03AtanP1 = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31023fe4e6b8f7db
  have hBridge3 : q11EdgeS000G023082F03AtanDown = N3.frac (7683113265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7683113265 : Int) * (7683113265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59030229442818960225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F03AtanDown ^ 2) = (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) := pow_two q11EdgeS000G023082F03AtanDown
  have hBridge10 : (q11EdgeS000G023082F03AtanDown ^ 2) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59030229442818960225 : Int) * (59030229442818960225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3484567988071850451335914584750132050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F03AtanP1 * (q11EdgeS000G023082F03AtanDown ^ 2)) = N3.frac (3484567988071850451335914584750132050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3484567988071850451335914584750132050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3484567988071850451335914584750132050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F03AtanP1 * (q11EdgeS000G023082F03AtanDown ^ 2)) = q11EdgeS000G023082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F03AtanDown ^ 2) 1 q11EdgeS000G023082F03AtanP1 q11EdgeS000G023082F03AtanP2 q11EdgeS000G023082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6de9e14a743bea0c : q11EdgeS000G023082F03AtanP3 = N3.frac (205694847844983373907409413314506861347099459214209561390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F03AtanP3_exact : (q11EdgeS000G023082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G023082F03AtanP3 = N3.frac (205694847844983373907409413314506861347099459214209561390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6de9e14a743bea0c
  have hBridge2 : q11EdgeS000G023082F03AtanP2 = N3.frac (3484567988071850451335914584750132050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b576e73005b04ed6
  have hBridge3 : q11EdgeS000G023082F03AtanDown = N3.frac (7683113265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7683113265 : Int) * (7683113265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59030229442818960225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F03AtanDown ^ 2) = (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) := pow_two q11EdgeS000G023082F03AtanDown
  have hBridge10 : (q11EdgeS000G023082F03AtanDown ^ 2) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3484567988071850451335914584750132050625 : Int) * (59030229442818960225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (205694847844983373907409413314506861347099459214209561390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F03AtanP2 * (q11EdgeS000G023082F03AtanDown ^ 2)) = N3.frac (205694847844983373907409413314506861347099459214209561390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205694847844983373907409413314506861347099459214209561390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (205694847844983373907409413314506861347099459214209561390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F03AtanP2 * (q11EdgeS000G023082F03AtanDown ^ 2)) = q11EdgeS000G023082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F03AtanDown ^ 2) 2 q11EdgeS000G023082F03AtanP2 q11EdgeS000G023082F03AtanP3 q11EdgeS000G023082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_acc18d4d668ce656 : q11EdgeS000G023082F03AtanP4 = N3.frac (12142214063495103709302122080802420874697728813541775811774225723374867562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F03AtanP4_exact : (q11EdgeS000G023082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G023082F03AtanP4 = N3.frac (12142214063495103709302122080802420874697728813541775811774225723374867562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_acc18d4d668ce656
  have hBridge2 : q11EdgeS000G023082F03AtanP3 = N3.frac (205694847844983373907409413314506861347099459214209561390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6de9e14a743bea0c
  have hBridge3 : q11EdgeS000G023082F03AtanDown = N3.frac (7683113265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7683113265 : Int) * (7683113265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59030229442818960225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F03AtanDown ^ 2) = (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) := pow_two q11EdgeS000G023082F03AtanDown
  have hBridge10 : (q11EdgeS000G023082F03AtanDown ^ 2) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205694847844983373907409413314506861347099459214209561390625 : Int) * (59030229442818960225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12142214063495103709302122080802420874697728813541775811774225723374867562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F03AtanP3 * (q11EdgeS000G023082F03AtanDown ^ 2)) = N3.frac (12142214063495103709302122080802420874697728813541775811774225723374867562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12142214063495103709302122080802420874697728813541775811774225723374867562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12142214063495103709302122080802420874697728813541775811774225723374867562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F03AtanP3 * (q11EdgeS000G023082F03AtanDown ^ 2)) = q11EdgeS000G023082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F03AtanDown ^ 2) 3 q11EdgeS000G023082F03AtanP3 q11EdgeS000G023082F03AtanP4 q11EdgeS000G023082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9038617994e93698 : q11EdgeS000G023082F03AtanP5 = N3.frac (716757682111939118765127650547429768194728683039752611617285505318427032361412827799431357900390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F03AtanP5_exact : (q11EdgeS000G023082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G023082F03AtanP5 = N3.frac (716757682111939118765127650547429768194728683039752611617285505318427032361412827799431357900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9038617994e93698
  have hBridge2 : q11EdgeS000G023082F03AtanP4 = N3.frac (12142214063495103709302122080802420874697728813541775811774225723374867562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_acc18d4d668ce656
  have hBridge3 : q11EdgeS000G023082F03AtanDown = N3.frac (7683113265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7683113265 : Int) * (7683113265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59030229442818960225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F03AtanDown ^ 2) = (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) := pow_two q11EdgeS000G023082F03AtanDown
  have hBridge10 : (q11EdgeS000G023082F03AtanDown ^ 2) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12142214063495103709302122080802420874697728813541775811774225723374867562890625 : Int) * (59030229442818960225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (716757682111939118765127650547429768194728683039752611617285505318427032361412827799431357900390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F03AtanP4 * (q11EdgeS000G023082F03AtanDown ^ 2)) = N3.frac (716757682111939118765127650547429768194728683039752611617285505318427032361412827799431357900390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (716757682111939118765127650547429768194728683039752611617285505318427032361412827799431357900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (716757682111939118765127650547429768194728683039752611617285505318427032361412827799431357900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F03AtanP4 * (q11EdgeS000G023082F03AtanDown ^ 2)) = q11EdgeS000G023082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F03AtanDown ^ 2) 4 q11EdgeS000G023082F03AtanP4 q11EdgeS000G023082F03AtanP5 q11EdgeS000G023082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e298775ed5e8c558 : q11EdgeS000G023082F03AtanP6 = N3.frac (42310370429970861340853645056123366782761752750907543516763267554922088742154175991351253944762186534913940683837890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F03AtanP6_exact : (q11EdgeS000G023082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G023082F03AtanP6 = N3.frac (42310370429970861340853645056123366782761752750907543516763267554922088742154175991351253944762186534913940683837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e298775ed5e8c558
  have hBridge2 : q11EdgeS000G023082F03AtanP5 = N3.frac (716757682111939118765127650547429768194728683039752611617285505318427032361412827799431357900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9038617994e93698
  have hBridge3 : q11EdgeS000G023082F03AtanDown = N3.frac (7683113265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7683113265 : Int) * (7683113265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59030229442818960225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F03AtanDown ^ 2) = (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanDown) := pow_two q11EdgeS000G023082F03AtanDown
  have hBridge10 : (q11EdgeS000G023082F03AtanDown ^ 2) = N3.frac (59030229442818960225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (716757682111939118765127650547429768194728683039752611617285505318427032361412827799431357900390625 : Int) * (59030229442818960225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (42310370429970861340853645056123366782761752750907543516763267554922088742154175991351253944762186534913940683837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F03AtanP5 * (q11EdgeS000G023082F03AtanDown ^ 2)) = N3.frac (42310370429970861340853645056123366782761752750907543516763267554922088742154175991351253944762186534913940683837890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42310370429970861340853645056123366782761752750907543516763267554922088742154175991351253944762186534913940683837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (42310370429970861340853645056123366782761752750907543516763267554922088742154175991351253944762186534913940683837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F03AtanP5 * (q11EdgeS000G023082F03AtanDown ^ 2)) = q11EdgeS000G023082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F03AtanDown ^ 2) 5 q11EdgeS000G023082F03AtanP5 q11EdgeS000G023082F03AtanP6 q11EdgeS000G023082F03AtanP5_exact hBridge19
def q11EdgeS000G023082F03AtanSeries : QI := ⟨((24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515 : Rat) / (1001 * 2 ^ 520)), ((24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G023082F03AtanShifted : QI := ⟨((24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515 : Rat) / (1001 * 2 ^ 520)), ((24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G023082F03AtanPositive : QI := ⟨((512407563414408481893151341757465059190565396477472806554789571299716275638368755843393224775950142627886882347240600386422737122946852871532769677587430713250146297731499923 : Rat) / (95462799072265625 * 2 ^ 520)), ((512407563414706492749402625824442697087731781125298937954629647433120397616312885036511371030284766646773587341057716153741524285235803171683759964264467954572374396200138861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G023082F03AtanValue : QI := ⟨((1719425837961 : Rat) / 1099511627776), ((1719425837963 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c06104c4d159873f : q11EdgeS000G023082F03AtanSeries.lo = N3.frac (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2dd275c4067d736d : q11EdgeS000G023082F03AtanSeries.hi = N3.frac (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F03AtanSeries_exact : atser q11EdgeS000G023082F03AtanRatio = q11EdgeS000G023082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082F03AtanRatio q11EdgeS000G023082F03AtanDown q11EdgeS000G023082F03AtanUp q11EdgeS000G023082F03AtanH0 q11EdgeS000G023082F03AtanP6 q11EdgeS000G023082F03AtanSeries
    q11EdgeS000G023082F03AtanDown_exact q11EdgeS000G023082F03AtanUp_exact q11EdgeS000G023082F03AtanH0_exact q11EdgeS000G023082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F03AtanDown = N3.frac (7683113265) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G023082F03AtanUp = N3.frac (3841556633) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G023082F03AtanH0 = N3.frac (198830004453844837668979161971366397144739185680777992901392762265255620519507298934474761635116996977745641079415300553177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7076784ddaa72049
  have hBridge7 : q11EdgeS000G023082F03AtanP6 = N3.frac (42310370429970861340853645056123366782761752750907543516763267554922088742154175991351253944762186534913940683837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e298775ed5e8c558
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (7683113265 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7683113265 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (7683113265 : Int) * (198830004453844837668979161971366397144739185680777992901392762265255620519507298934474761635116996977745641079415300553177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (1527633444699344352546305478350788716078003762469283452780766568735176906629232719707783406926480489306682444773184614124076046592905 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanH0) = N3.frac (1527633444699344352546305478350788716078003762469283452780766568735176906629232719707783406926480489306682444773184614124076046592905) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7683113265 : Int) * (42310370429970861340853645056123366782761752750907543516763267554922088742154175991351253944762186534913940683837890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (325075368297572878331388326754303108805097195895147988382208610815966016056351914234295344457385932636801683301418068570556640625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanP6) = N3.frac (325075368297572878331388326754303108805097195895147988382208610815966016056351914234295344457385932636801683301418068570556640625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (325075368297572878331388326754303108805097195895147988382208610815966016056351914234295344457385932636801683301418068570556640625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (325075368297572878331388326754303108805097195895147988382208610815966016056351914234295344457385932636801683301418068570556640625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanP6) / (13 : Rat)) = N3.frac (325075368297572878331388326754303108805097195895147988382208610815966016056351914234295344457385932636801683301418068570556640625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((1527633444699344352546305478350788716078003762469283452780766568735176906629232719707783406926480489306682444773184614124076046592905 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (325075368297572878331388326754303108805097195895147988382208610815966016056351914234295344457385932636801683301418068570556640625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanH0) - ((q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanP6) / (13 : Rat))) = N3.frac (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((1527633444699344352546305478350788716078003762469283452780766568735176906629232719707783406926480489306682444773184614124076046592905 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (325075368297572878331388326754303108805097195895147988382208610815966016056351914234295344457385932636801683301418068570556640625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (24008341684650364125944312192427547086744460382872357724517455609180650571495153191627271813227512578485320094917372294967060807260251648719187408893257984765 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanH0) + ((q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanP6) / (13 : Rat))) = N3.frac (24008341684650364125944312192427547086744460382872357724517455609180650571495153191627271813227512578485320094917372294967060807260251648719187408893257984765) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3841556633 : Int) * 1099511627776 - (7683113265 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G023082F03AtanUp - q11EdgeS000G023082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((24008341684650364125944312192427547086744460382872357724517455609180650571495153191627271813227512578485320094917372294967060807260251648719187408893257984765 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanH0) + ((q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G023082F03AtanUp - q11EdgeS000G023082F03AtanDown)) = N3.frac (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082F03AtanSeries.lo = N3.frac (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c06104c4d159873f
  have hBridge52 : q11EdgeS000G023082F03AtanSeries.hi = N3.frac (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2dd275c4067d736d
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanH0) - ((q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanP6) / (13 : Rat))) = q11EdgeS000G023082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanH0) + ((q11EdgeS000G023082F03AtanDown * q11EdgeS000G023082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G023082F03AtanUp - q11EdgeS000G023082F03AtanDown)) = q11EdgeS000G023082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e21c973492261f2c : q11EdgeS000G023082F03AtanShifted.lo = N3.frac (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5fede83d5aef196 : q11EdgeS000G023082F03AtanShifted.hi = N3.frac (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F03AtanShifted_exact : atanS q11EdgeS000G023082F03AtanReduced = q11EdgeS000G023082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082F03AtanReduced q11EdgeS000G023082F03AtanRatio q11EdgeS000G023082F03AtanIndex q11EdgeS000G023082F03AtanSeries q11EdgeS000G023082F03AtanShifted
    q11EdgeS000G023082F03AtanIndex_exact q11EdgeS000G023082F03AtanRatio_exact q11EdgeS000G023082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F03AtanSeries.lo = N3.frac (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c06104c4d159873f
  have hBridge5 : q11EdgeS000G023082F03AtanSeries.hi = N3.frac (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2dd275c4067d736d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082F03AtanSeries.lo) = N3.frac (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082F03AtanSeries.hi) = N3.frac (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082F03AtanShifted.lo = N3.frac (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e21c973492261f2c
  have hBridge17 : q11EdgeS000G023082F03AtanShifted.hi = N3.frac (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5fede83d5aef196
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082F03AtanSeries.lo) = q11EdgeS000G023082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082F03AtanSeries.hi) = q11EdgeS000G023082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8050d5fd4f773257 : q11EdgeS000G023082F03AtanPositive.lo = N3.frac (512407563414408481893151341757465059190565396477472806554789571299716275638368755843393224775950142627886882347240600386422737122946852871532769677587430713250146297731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_086f4b1812fc680e : q11EdgeS000G023082F03AtanPositive.hi = N3.frac (512407563414706492749402625824442697087731781125298937954629647433120397616312885036511371030284766646773587341057716153741524285235803171683759964264467954572374396200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F03AtanPositive_exact : atanP q11EdgeS000G023082F03AtanMagnitude = q11EdgeS000G023082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082F03AtanMagnitude q11EdgeS000G023082F03AtanReduced q11EdgeS000G023082F03AtanShifted q11EdgeS000G023082F03AtanPositive
    q11EdgeS000G023082F03AtanReduced_exact q11EdgeS000G023082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F03AtanMagnitude = N3.frac (2461453541737823143327) (17200023975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17200023975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17200023974999999999 rfl
  have hInt7 : (1 : Int) * 17200023975000000000 < (2461453541737823143327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2444253517762823143326 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082F03AtanShifted.lo = N3.frac (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e21c973492261f2c
  have hBridge24 : q11EdgeS000G023082F03AtanShifted.hi = N3.frac (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5fede83d5aef196
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (24008341687775234424810620416040525913767419854926704465325091731190666688080150302185857198967938987651875558048359053019588836778595072374154982484854450941 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512407563414408481893151341757465059190565396477472806554789571299716275638368755843393224775950142627886882347240600386422737122946852871532769677587430713250146297731499923 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082F03AtanShifted.hi) = N3.frac (512407563414408481893151341757465059190565396477472806554789571299716275638368755843393224775950142627886882347240600386422737122946852871532769677587430713250146297731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (24008341684650364125944312142365940368918237119838555404354776853195682403642362980767145747568746105807125302835889248529627181192792420300804849027535328515 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512407563414706492749402625824442697087731781125298937954629647433120397616312885036511371030284766646773587341057716153741524285235803171683759964264467954572374396200138861 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082F03AtanShifted.lo) = N3.frac (512407563414706492749402625824442697087731781125298937954629647433120397616312885036511371030284766646773587341057716153741524285235803171683759964264467954572374396200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082F03AtanPositive.lo = N3.frac (512407563414408481893151341757465059190565396477472806554789571299716275638368755843393224775950142627886882347240600386422737122946852871532769677587430713250146297731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8050d5fd4f773257
  have hBridge46 : q11EdgeS000G023082F03AtanPositive.hi = N3.frac (512407563414706492749402625824442697087731781125298937954629647433120397616312885036511371030284766646773587341057716153741524285235803171683759964264467954572374396200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_086f4b1812fc680e
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (512407563414408481893151341757465059190565396477472806554789571299716275638368755843393224775950142627886882347240600386422737122946852871532769677587430713250146297731499923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512407563414408481893151341757465059190565396477472806554789571299716275638368755843393224775950142627886882347240600386422737122946852871532769677587430713250146297731499923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082F03AtanShifted.hi) = q11EdgeS000G023082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (512407563414706492749402625824442697087731781125298937954629647433120397616312885036511371030284766646773587341057716153741524285235803171683759964264467954572374396200138861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512407563414706492749402625824442697087731781125298937954629647433120397616312885036511371030284766646773587341057716153741524285235803171683759964264467954572374396200138861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082F03AtanShifted.lo) = q11EdgeS000G023082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082F03AtanValue_exact : atanI q11EdgeS000G023082F03AtanArgument = q11EdgeS000G023082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082F03AtanArgument q11EdgeS000G023082F03AtanMagnitude q11EdgeS000G023082F03AtanPositive q11EdgeS000G023082F03AtanValue
    q11EdgeS000G023082F03AtanMagnitude_exact q11EdgeS000G023082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F03AtanArgument = N3.frac (2461453541737823143327) (17200023975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17200023975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17200023974999999999 rfl
  have hInt7 : (0 : Int) * 17200023975000000000 ≤ (2461453541737823143327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2461453541737823143327 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082F03AtanPositive.lo = N3.frac (512407563414408481893151341757465059190565396477472806554789571299716275638368755843393224775950142627886882347240600386422737122946852871532769677587430713250146297731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8050d5fd4f773257
  have hBridge10 : q11EdgeS000G023082F03AtanPositive.hi = N3.frac (512407563414706492749402625824442697087731781125298937954629647433120397616312885036511371030284766646773587341057716153741524285235803171683759964264467954572374396200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_086f4b1812fc680e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1719425837961 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (512407563414408481893151341757465059190565396477472806554789571299716275638368755843393224775950142627886882347240600386422737122946852871532769677587430713250146297731499923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 65573476072593999785241643306262705944001832844619757119257489946404728384293868615299367101981867076624192521455070168475752536711284079878122360941213688901416527748661248 rfl
  have hInt13 : (512407563414408481893151341757465059190565396477472806554789571299716275638368755843393224775950142627886882347240600386422737122946852871532769677587430713250146297731499923 : Int) * 1099511627776 < ((1719425837961 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 262092923777809801403078645346179969192884035964291028308019976000018264635814054328515969139841139054179564559713692939546894843531843764760063250755323911098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G023082F03AtanPositive.lo) = N3.frac (1719425837961) 1099511627776 := root129_rdn_cert (1719425837961 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1719425837963 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (512407563414706492749402625824442697087731781125298937954629647433120397616312885036511371030284766646773587341057716153741524285235803171683759964264467954572374396200138861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65573477873959088369677407558737312847362199302736587210914307997387994472360390858583781663226836022785408414401242974868731733847264917874039956420223167319828135344603135 rfl
  have hInt17 : (512407563414706492749402625824442697087731781125298937954629647433120397616312885036511371030284766646773587341057716153741524285235803171683759964264467954572374396200138861 : Int) * 1099511627776 ≤ (1719425837963 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 262092921976444712818642881093705362289523669506174198216363157949034998547747532085231554578596170108018348666767520133153915646395862926764145655276314432680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G023082F03AtanPositive.hi) = N3.frac (1719425837963) 1099511627776 := root129_rup_cert (1719425837963 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082F03AtanValue.lo = N3.frac (1719425837961) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G023082F03AtanValue.hi = N3.frac (1719425837963) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719425837961 : Int) * 1099511627776 = (1719425837961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082F03AtanPositive.lo) = q11EdgeS000G023082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719425837963 : Int) * 1099511627776 = (1719425837963 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082F03AtanPositive.hi) = q11EdgeS000G023082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082F03 : EV := ⟨⟨((2554596763805 : Rat) / 549755813888), ((5109193527617 : Rat) / 1099511627776)⟩, ⟨((3905290050969 : Rat) / 2199023255552), ((3905290050971 : Rat) / 2199023255552)⟩, ⟨((1719425837961 : Rat) / 1099511627776), ((1719425837963 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G023082F03AtU_exact : edge q11EdgeS000G023082F03U q11EdgeS000G023082Y = q11EdgeS000G023082F03 := by
  refine q11Edge082_exact q11EdgeS000G023082F03U q11EdgeS000G023082Y q11EdgeS000G023082F03LogArgument q11EdgeS000G023082F03AtanArgument q11EdgeS000G023082F03LogValue q11EdgeS000G023082F03AtanValue q11EdgeS000G023082F03
    q11EdgeS000G023082F03LogArgument_exact q11EdgeS000G023082F03AtanArgument_exact q11EdgeS000G023082F03LogValue_exact q11EdgeS000G023082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F03U = N3.frac (7384360625213469429981) (1250406181029753845000) := rfl
  have hBridge5 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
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
  have hInt17 : 0 < (1250406181029753845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250406181029753844999 rfl
  have hInt18 : (0 : Int) * 1250406181029753845000 ≤ (7384360625213469429981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7384360625213469429981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082F03LogValue.lo = N3.frac (3905290050969) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G023082F03LogValue.hi = N3.frac (3905290050971) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3905290050969 : Int) * (2199023255552 : Int) = (3905290050969 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F03LogValue.lo) = N3.frac (3905290050969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905290050971 : Int) * (2199023255552 : Int) = (3905290050971 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F03LogValue.hi) = N3.frac (3905290050971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082F03AtanValue.lo = N3.frac (1719425837961) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G023082F03AtanValue.hi = N3.frac (1719425837963) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3905290050969 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706266795417 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F03LogValue.lo) - (1 : Rat)) = N3.frac (1706266795417) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7384360625213469429981 : Int) * (1706266795417 : Int) * (2749672270970392764009089597440000 : Int) = (12599689340186461055838174533197077 : Int) * 1250406181029753845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F03LogValue.lo) - (1 : Rat))) = N3.frac (12599689340186461055838174533197077) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (1719425837961 : Int) * (4296362923391238693764202496 : Int) = (277257802839034360452890625 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082F03AtanValue.lo) = N3.frac (277257802839034360452890625) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12599689340186461055838174533197077 : Int) * 4296362923391238693764202496 + (277257802839034360452890625 : Int) * 2749672270970392764009089597440000) * (2749672270970392764009089597440000 : Int) = (12777134334003443046528024533197077 : Int) * 2749672270970392764009089597440000 * 4296362923391238693764202496 := rfl
  have hBridge57 : ((q11EdgeS000G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F03AtanValue.lo)) = N3.frac (12777134334003443046528024533197077) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905290050971 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706266795419 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706266795419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7384360625213469429981 : Int) * (1706266795419 : Int) * (2749672270970392764009089597440000 : Int) = (12599689340201229777088601472057039 : Int) * 1250406181029753845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F03LogValue.hi) - (1 : Rat))) = N3.frac (12599689340201229777088601472057039) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (1719425837963 : Int) * (4296362923391238693764202496 : Int) = (277257802839356860902421875 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082F03AtanValue.hi) = N3.frac (277257802839356860902421875) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12599689340201229777088601472057039 : Int) * 4296362923391238693764202496 + (277257802839356860902421875 : Int) * 2749672270970392764009089597440000) * (2749672270970392764009089597440000 : Int) = (12777134334018418168066151472057039 : Int) * 2749672270970392764009089597440000 * 4296362923391238693764202496 := rfl
  have hBridge77 : ((q11EdgeS000G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F03AtanValue.hi)) = N3.frac (12777134334018418168066151472057039) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749672270970392764009089597440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5109193527610 : Int) * 2749672270970392764009089597440000 ≤ (12777134334003443046528024533197077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2122527061718033248152256356810752 rfl
  have hInt80 : (12777134334003443046528024533197077 : Int) * 1099511627776 < ((5109193527610 : Int)+1) * 2749672270970392764009089597440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627145209252359515856833240629247 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F03AtanValue.lo))) = N3.frac (5109193527610) 1099511627776 := root129_rdn_cert (5109193527610 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749672270970392764009089597440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5109193527617 : Int)-1) * 2749672270970392764009089597440000 < (12777134334018418168066151472057039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2089813694425064056130567105675263 rfl
  have hInt84 : (12777134334018418168066151472057039 : Int) * 1099511627776 ≤ (5109193527617 : Int) * 2749672270970392764009089597440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659858576545328707878522491764736 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F03AtanValue.hi))) = N3.frac (5109193527617) 1099511627776 := root129_rup_cert (5109193527617 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082F03.g.lo = N3.frac (2554596763805) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5109193527610 : Int) * 549755813888 = (2554596763805 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F03AtanValue.lo))) = q11EdgeS000G023082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082F03.g.hi = N3.frac (5109193527617) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5109193527617 : Int) * 1099511627776 = (5109193527617 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F03AtanValue.hi))) = q11EdgeS000G023082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082F03.l.lo = N3.frac (3905290050969) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3905290050969 : Int) * 2199023255552 = (3905290050969 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F03LogValue.lo) = q11EdgeS000G023082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082F03.l.hi = N3.frac (3905290050971) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905290050971 : Int) * 2199023255552 = (3905290050971 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F03LogValue.hi) = q11EdgeS000G023082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082F03.a.lo = N3.frac (1719425837961) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1719425837961 : Int) * 1099511627776 = (1719425837961 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G023082F03AtanValue.lo = q11EdgeS000G023082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082F03.a.hi = N3.frac (1719425837963) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1719425837963 : Int) * 1099511627776 = (1719425837963 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G023082F03AtanValue.hi = q11EdgeS000G023082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082F03_exact : edge (q11EdgeS000G023082X + frequencyEdge 3) q11EdgeS000G023082Y = q11EdgeS000G023082F03 := by
  rw [q11EdgeS000G023082F03U_exact]
  exact q11EdgeS000G023082F03AtU_exact

end Li2Lean.P0.Q11Data
end
