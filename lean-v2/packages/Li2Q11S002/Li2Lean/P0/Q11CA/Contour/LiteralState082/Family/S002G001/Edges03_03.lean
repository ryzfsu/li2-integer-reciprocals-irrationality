/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G001.Coordinates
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
def q11EdgeS002G001082P03U : Rat := ((2222953781448386821239 : Rat) / 1254897082754918961250)
def q11EdgeS002G001082P03LogArgument : Rat := ((4973624504049520476312569300778814941495121 : Rat) / 1574766688306805927808094783054779001562500)
def q11EdgeS002G001082P03AtanArgument : Rat := ((2222953781448386821239 : Rat) / 179167490337500000000)
theorem q11EdgeS002G001082P03U_exact : q11EdgeS002G001082X - pinnedEdge 3 = q11EdgeS002G001082P03U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254897082754918961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029057832680844688081 : Int) * 32 - (20 : Int) * 5019588331019675845000) * (1254897082754918961250 : Int) = (2222953781448386821239 : Int) * 5019588331019675845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G001082X - pinnedEdge 3) = N3.frac (2222953781448386821239) (1254897082754918961250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G001082P03U = N3.frac (2222953781448386821239) (1254897082754918961250) := rfl
  have hInt9 : (1254897082754918961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254897082754918961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2222953781448386821239 : Int) * 1254897082754918961250 = (2222953781448386821239 : Int) * 1254897082754918961250 := rfl
  have hBridge12 : (q11EdgeS002G001082X - pinnedEdge 3) = q11EdgeS002G001082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G001082P03LogArgument_exact : q11EdgeS002G001082P03U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082P03LogArgument := by
  have hBridge1 : q11EdgeS002G001082P03U = N3.frac (2222953781448386821239) (1254897082754918961250) := rfl
  have hInt2 : (1254897082754918961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254897082754918961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1574766688306805927808094783054779001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222953781448386821239 : Int) * (2222953781448386821239 : Int) * (1574766688306805927808094783054779001562500 : Int) = (4941523514455682320448663050778814941495121 : Int) * 1254897082754918961250 * 1254897082754918961250 := rfl
  have hBridge6 : (q11EdgeS002G001082P03U * q11EdgeS002G001082P03U) = N3.frac (4941523514455682320448663050778814941495121) (1574766688306805927808094783054779001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P03U ^ 2) = (q11EdgeS002G001082P03U * q11EdgeS002G001082P03U) := pow_two q11EdgeS002G001082P03U
  have hBridge8 : (q11EdgeS002G001082P03U ^ 2) = N3.frac (4941523514455682320448663050778814941495121) (1574766688306805927808094783054779001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt10 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143333992270000000 : Int) * (143333992270000000 : Int) * (1007850680516355793797180661155058561 : Int) = (20544633340056419752900000000000000 : Int) * 1003917666203935169 * 1003917666203935169 := rfl
  have hBridge14 : (q11EdgeS002G001082Y * q11EdgeS002G001082Y) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G001082Y ^ 2) = (q11EdgeS002G001082Y * q11EdgeS002G001082Y) := pow_two q11EdgeS002G001082Y
  have hBridge16 : (q11EdgeS002G001082Y ^ 2) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := hBridge15.trans hBridge14
  have hInt17 : (1574766688306805927808094783054779001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1574766688306805927808094783054779001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4941523514455682320448663050778814941495121 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 1574766688306805927808094783054779001562500) * (1574766688306805927808094783054779001562500 : Int) = (4973624504049520476312569300778814941495121 : Int) * 1574766688306805927808094783054779001562500 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082P03U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (4973624504049520476312569300778814941495121) (1574766688306805927808094783054779001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082P03LogArgument = N3.frac (4973624504049520476312569300778814941495121) (1574766688306805927808094783054779001562500) := rfl
  have hInt23 : (1574766688306805927808094783054779001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1574766688306805927808094783054779001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4973624504049520476312569300778814941495121 : Int) * 1574766688306805927808094783054779001562500 = (4973624504049520476312569300778814941495121 : Int) * 1574766688306805927808094783054779001562500 := rfl
  have hBridge26 : ((q11EdgeS002G001082P03U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082P03AtanArgument_exact : q11EdgeS002G001082P03U / q11EdgeS002G001082Y = q11EdgeS002G001082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G001082P03U = N3.frac (2222953781448386821239) (1254897082754918961250) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (1254897082754918961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179167490337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2222953781448386821239 : Int) * 1003917666203935169 * (179167490337500000000 : Int) = (2222953781448386821239 : Int) * 1254897082754918961250 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082P03U / q11EdgeS002G001082Y) = N3.frac (2222953781448386821239) (179167490337500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082P03AtanArgument = N3.frac (2222953781448386821239) (179167490337500000000) := rfl
  have hInt10 : (179167490337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (179167490337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2222953781448386821239 : Int) * 179167490337500000000 = (2222953781448386821239 : Int) * 179167490337500000000 := rfl
  have hBridge13 : (q11EdgeS002G001082P03U / q11EdgeS002G001082Y) = q11EdgeS002G001082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082P03LogK : Int := 2
def q11EdgeS002G001082P03LogDown : Rat := ((217038419683 : Rat) / 274877906944)
def q11EdgeS002G001082P03LogUp : Rat := ((868153678733 : Rat) / 1099511627776)
def q11EdgeS002G001082P03LogY : Rat := ((-57839487261 : Rat) / 491916326627)
theorem q11EdgeS002G001082P03LogK_exact : logRed q11EdgeS002G001082P03LogArgument = q11EdgeS002G001082P03LogK := by
  have hBridge1 : q11EdgeS002G001082P03LogArgument = N3.frac (4973624504049520476312569300778814941495121) (1574766688306805927808094783054779001562500) := rfl
  have hInt2 : (1574766688306805927808094783054779001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-20262585479839151137510632250137068998719 : Int) * 4973624504049520476312569300778814941495121 + (63995823893305339485908120925712633771708 : Int) * 1574766688306805927808094783054779001562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082P03LogArgument.num = (4973624504049520476312569300778814941495121 : Int) ∧ q11EdgeS002G001082P03LogArgument.den = (1574766688306805927808094783054779001562500 : Nat) := N3.canonical hInt2 (-20262585479839151137510632250137068998719) (63995823893305339485908120925712633771708) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4973624504049520476312569300778814941495121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4973624504049520476312569300778814941495121 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4973624504049520476312569300778814941495121 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1574766688306805927808094783054779001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1574766688306805927808094783054779001562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1574766688306805927808094783054779001562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1574766688306805927808094783054779001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3149533376613611855616189566109558003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4973624504049520476312569300778814941495121 : Int) * 1 * (3149533376613611855616189566109558003125000 : Int) = (4973624504049520476312569300778814941495121 : Int) * 1574766688306805927808094783054779001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G001082P03LogArgument / pow2z (1 : Int)) = N3.frac (4973624504049520476312569300778814941495121) (3149533376613611855616189566109558003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3149533376613611855616189566109558003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3149533376613611855616189566109558003124999 rfl
  have hInt41 : (4 : Int) * 3149533376613611855616189566109558003125000 < (4973624504049520476312569300778814941495121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2322740005694114006472949637898212811985362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G001082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G001082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4973624504049520476312569300778814941495121 : Int) - (Nat.log2 1574766688306805927808094783054779001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G001082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G001082P03LogDown_exact : rdn (q11EdgeS002G001082P03LogArgument / pow2z q11EdgeS002G001082P03LogK) = q11EdgeS002G001082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G001082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P03LogArgument = N3.frac (4973624504049520476312569300778814941495121) (1574766688306805927808094783054779001562500) := rfl
  have hInt10 : (1574766688306805927808094783054779001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4973624504049520476312569300778814941495121 : Int) * 1 * (6299066753227223711232379132219116006250000 : Int) = (4973624504049520476312569300778814941495121 : Int) * 1574766688306805927808094783054779001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P03LogArgument / pow2z q11EdgeS002G001082P03LogK) = N3.frac (4973624504049520476312569300778814941495121) (6299066753227223711232379132219116006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6299066753227223711232379132219116006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (868153678732 : Int) * 6299066753227223711232379132219116006250000 ≤ (4973624504049520476312569300778814941495121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1439464625148309119545573340569293797080896 rfl
  have hInt18 : (4973624504049520476312569300778814941495121 : Int) * 1099511627776 < ((868153678732 : Int)+1) * 6299066753227223711232379132219116006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4859602128078914591686805791649822209169103 rfl
  have hBridge19 : (rdn (q11EdgeS002G001082P03LogArgument / pow2z q11EdgeS002G001082P03LogK)) = N3.frac (868153678732) 1099511627776 := root129_rdn_cert (868153678732 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P03LogDown = N3.frac (217038419683) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868153678732 : Int) * 274877906944 = (217038419683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G001082P03LogArgument / pow2z q11EdgeS002G001082P03LogK)) = q11EdgeS002G001082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P03LogUp_exact : rup (q11EdgeS002G001082P03LogArgument / pow2z q11EdgeS002G001082P03LogK) = q11EdgeS002G001082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G001082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P03LogArgument = N3.frac (4973624504049520476312569300778814941495121) (1574766688306805927808094783054779001562500) := rfl
  have hInt10 : (1574766688306805927808094783054779001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4973624504049520476312569300778814941495121 : Int) * 1 * (6299066753227223711232379132219116006250000 : Int) = (4973624504049520476312569300778814941495121 : Int) * 1574766688306805927808094783054779001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P03LogArgument / pow2z q11EdgeS002G001082P03LogK) = N3.frac (4973624504049520476312569300778814941495121) (6299066753227223711232379132219116006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6299066753227223711232379132219116006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((868153678733 : Int)-1) * 6299066753227223711232379132219116006250000 < (4973624504049520476312569300778814941495121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1439464625148309119545573340569293797080895 rfl
  have hInt18 : (4973624504049520476312569300778814941495121 : Int) * 1099511627776 ≤ (868153678733 : Int) * 6299066753227223711232379132219116006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4859602128078914591686805791649822209169104 rfl
  have hBridge19 : (rup (q11EdgeS002G001082P03LogArgument / pow2z q11EdgeS002G001082P03LogK)) = N3.frac (868153678733) 1099511627776 := root129_rup_cert (868153678733 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P03LogUp = N3.frac (868153678733) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868153678733 : Int) * 1099511627776 = (868153678733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G001082P03LogArgument / pow2z q11EdgeS002G001082P03LogK)) = q11EdgeS002G001082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P03LogY_exact : logCoordinate q11EdgeS002G001082P03LogDown = q11EdgeS002G001082P03LogY := by
  have hBridge1 : q11EdgeS002G001082P03LogDown = N3.frac (217038419683) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((217038419683 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-57839487261 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082P03LogDown - (1 : Rat)) = N3.frac (-57839487261) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((217038419683 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (491916326627 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082P03LogDown + (1 : Rat)) = N3.frac (491916326627) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-57839487261 : Int) * 274877906944 * (491916326627 : Int) = (-57839487261 : Int) * 274877906944 * (491916326627 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082P03LogDown - (1 : Rat)) / (q11EdgeS002G001082P03LogDown + (1 : Rat))) = N3.frac (-57839487261) (491916326627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082P03LogDown = ((q11EdgeS002G001082P03LogDown - (1 : Rat)) / (q11EdgeS002G001082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082P03LogDown = N3.frac (-57839487261) (491916326627) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082P03LogY = N3.frac (-57839487261) (491916326627) := rfl
  have hInt23 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-57839487261 : Int) * 491916326627 = (-57839487261 : Int) * 491916326627 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082P03LogDown = q11EdgeS002G001082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082P03LogH0 : Rat := ((320912453772352205804720917393531589092029817734371346087160179717435084520680130558363527393677486525106832565280457708 : Rat) / 319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865)
def q11EdgeS002G001082P03LogH1 : Rat := ((1331109899496739304836475751757306817677488606324923079697071078745808814786670069400186491107649 : Rat) / 3960152223009376058325121992033463154227804001497875975773650183278555578767782082121560362387555)
def q11EdgeS002G001082P03LogH2 : Rat := ((1101924803360006636331689755619101851672814557457815161794521098486988128 : Rat) / 5455168269144984314463126076845866462780348906035998852913550468086410265)
def q11EdgeS002G001082P03LogH3 : Rat := ((651110723058309377569739601719086381889746941415 : Rat) / 4508744992949604644200054732823251337953441883357)
def q11EdgeS002G001082P03LogH4 : Rat := ((2691907053003753272707508 : Rat) / 23956185567817933570515771)
def q11EdgeS002G001082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P03LogP1 : Rat := ((3345406286615381282121 : Rat) / 241981672402201349197129)
def q11EdgeS002G001082P03LogP2 : Rat := ((11191743222525714615367359747596885794258641 : Rat) / 58555129778566294080520191335366900492901842641)
def q11EdgeS002G001082P03LogP3 : Rat := ((37440928134822611764338923966730509341027778839955019919263057561 : Rat) / 14169268231545413803800327472326925877351555600093503514061170046977689)
def q11EdgeS002G001082P03LogP4 : Rat := ((125255116358950267250764346847217005754088205018572352965566199472035422713358803166881 : Rat) / 3428703223384741176039066659769232168162600867097728117552943881626455046552192278893125854881)
def q11EdgeS002G001082P03LogP5 : Rat := ((419029253697973310519272840961815014235900396369254130398468466447831068755740108002795349381103304904634601 : Rat) / 829683340165458231507067772391783664759685703991799925459875219043272325794088131164339894020520298437839441115836649)
def q11EdgeS002G001082P03LogP6 : Rat := ((1401823099596951417858269882629323211745656523147310598031063792536438593979006109545395519232132420597458720340266314398399268721 : Rat) / 200768162217482098327171170459452827069993334232762093264184672515718063723836534558033247222037549403792832710708459776845544679163263780721)
theorem q11EdgeS002G001082P03LogH6_exact : hsum (q11EdgeS002G001082P03LogY ^ 2) 6 0 = q11EdgeS002G001082P03LogH6 := by
  have hBridge1 : q11EdgeS002G001082P03LogY = N3.frac (-57839487261) (491916326627) := rfl
  have hInt2 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57839487261 : Int) * (-57839487261 : Int) * (241981672402201349197129 : Int) = (3345406286615381282121 : Int) * 491916326627 * 491916326627 := rfl
  have hBridge6 : (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) = N3.frac (3345406286615381282121) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P03LogY ^ 2) = (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) := pow_two q11EdgeS002G001082P03LogY
  have hBridge8 : (q11EdgeS002G001082P03LogY ^ 2) = N3.frac (3345406286615381282121) (241981672402201349197129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082P03LogH5_exact : hsum (q11EdgeS002G001082P03LogY ^ 2) 5 1 = q11EdgeS002G001082P03LogH5 := by
  have hBridge1 : q11EdgeS002G001082P03LogY = N3.frac (-57839487261) (491916326627) := rfl
  have hInt2 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57839487261 : Int) * (-57839487261 : Int) * (241981672402201349197129 : Int) = (3345406286615381282121 : Int) * 491916326627 * 491916326627 := rfl
  have hBridge6 : (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) = N3.frac (3345406286615381282121) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P03LogY ^ 2) = (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) := pow_two q11EdgeS002G001082P03LogY
  have hBridge8 : (q11EdgeS002G001082P03LogY ^ 2) = N3.frac (3345406286615381282121) (241981672402201349197129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3345406286615381282121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 241981672402201349197129 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH6)) = q11EdgeS002G001082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P03LogY ^ 2) 5 0 q11EdgeS002G001082P03LogH6 q11EdgeS002G001082P03LogH5 q11EdgeS002G001082P03LogH6_exact hBridge32
theorem q11EdgeS002G001082P03LogH4_exact : hsum (q11EdgeS002G001082P03LogY ^ 2) 4 2 = q11EdgeS002G001082P03LogH4 := by
  have hBridge1 : q11EdgeS002G001082P03LogY = N3.frac (-57839487261) (491916326627) := rfl
  have hInt2 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57839487261 : Int) * (-57839487261 : Int) * (241981672402201349197129 : Int) = (3345406286615381282121 : Int) * 491916326627 * 491916326627 := rfl
  have hBridge6 : (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) = N3.frac (3345406286615381282121) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P03LogY ^ 2) = (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) := pow_two q11EdgeS002G001082P03LogY
  have hBridge8 : (q11EdgeS002G001082P03LogY ^ 2) = N3.frac (3345406286615381282121) (241981672402201349197129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P03LogH4 = N3.frac (2691907053003753272707508) (23956185567817933570515771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2661798396424214841168419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3345406286615381282121 : Int) * (1 : Int) * (2661798396424214841168419 : Int) = (3345406286615381282121 : Int) * 241981672402201349197129 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH5) = N3.frac (3345406286615381282121) (2661798396424214841168419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2661798396424214841168419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23956185567817933570515771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2661798396424214841168419 + (3345406286615381282121 : Int) * 9) * (23956185567817933570515771 : Int) = (2691907053003753272707508 : Int) * 9 * 2661798396424214841168419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH5)) = N3.frac (2691907053003753272707508) (23956185567817933570515771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23956185567817933570515771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23956185567817933570515771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2691907053003753272707508 : Int) * 23956185567817933570515771 = (2691907053003753272707508 : Int) * 23956185567817933570515771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH5)) = q11EdgeS002G001082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P03LogY ^ 2) 4 1 q11EdgeS002G001082P03LogH5 q11EdgeS002G001082P03LogH4 q11EdgeS002G001082P03LogH5_exact hBridge32
theorem q11EdgeS002G001082P03LogH3_exact : hsum (q11EdgeS002G001082P03LogY ^ 2) 3 3 = q11EdgeS002G001082P03LogH3 := by
  have hBridge1 : q11EdgeS002G001082P03LogY = N3.frac (-57839487261) (491916326627) := rfl
  have hInt2 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57839487261 : Int) * (-57839487261 : Int) * (241981672402201349197129 : Int) = (3345406286615381282121 : Int) * 491916326627 * 491916326627 := rfl
  have hBridge6 : (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) = N3.frac (3345406286615381282121) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P03LogY ^ 2) = (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) := pow_two q11EdgeS002G001082P03LogY
  have hBridge8 : (q11EdgeS002G001082P03LogY ^ 2) = N3.frac (3345406286615381282121) (241981672402201349197129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P03LogH3 = N3.frac (651110723058309377569739601719086381889746941415) (4508744992949604644200054732823251337953441883357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P03LogH4 = N3.frac (2691907053003753272707508) (23956185567817933570515771) := rfl
  have hInt19 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23956185567817933570515771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (644106427564229234885722104689035905421920269051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3345406286615381282121 : Int) * (2691907053003753272707508 : Int) * (644106427564229234885722104689035905421920269051 : Int) = (1000613642011448954859642432864353781118096052 : Int) * 241981672402201349197129 * 23956185567817933570515771 := rfl
  have hBridge23 : ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH4) = N3.frac (1000613642011448954859642432864353781118096052) (644106427564229234885722104689035905421920269051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (644106427564229234885722104689035905421920269051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4508744992949604644200054732823251337953441883357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 644106427564229234885722104689035905421920269051 + (1000613642011448954859642432864353781118096052 : Int) * 7) * (4508744992949604644200054732823251337953441883357 : Int) = (651110723058309377569739601719086381889746941415 : Int) * 7 * 644106427564229234885722104689035905421920269051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH4)) = N3.frac (651110723058309377569739601719086381889746941415) (4508744992949604644200054732823251337953441883357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4508744992949604644200054732823251337953441883357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4508744992949604644200054732823251337953441883357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (651110723058309377569739601719086381889746941415 : Int) * 4508744992949604644200054732823251337953441883357 = (651110723058309377569739601719086381889746941415 : Int) * 4508744992949604644200054732823251337953441883357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH4)) = q11EdgeS002G001082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P03LogY ^ 2) 3 2 q11EdgeS002G001082P03LogH4 q11EdgeS002G001082P03LogH3 q11EdgeS002G001082P03LogH4_exact hBridge32
theorem q11EdgeS002G001082P03LogH2_exact : hsum (q11EdgeS002G001082P03LogY ^ 2) 2 4 = q11EdgeS002G001082P03LogH2 := by
  have hBridge1 : q11EdgeS002G001082P03LogY = N3.frac (-57839487261) (491916326627) := rfl
  have hInt2 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57839487261 : Int) * (-57839487261 : Int) * (241981672402201349197129 : Int) = (3345406286615381282121 : Int) * 491916326627 * 491916326627 := rfl
  have hBridge6 : (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) = N3.frac (3345406286615381282121) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P03LogY ^ 2) = (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) := pow_two q11EdgeS002G001082P03LogY
  have hBridge8 : (q11EdgeS002G001082P03LogY ^ 2) = N3.frac (3345406286615381282121) (241981672402201349197129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P03LogH2 = N3.frac (1101924803360006636331689755619101851672814557457815161794521098486988128) (5455168269144984314463126076845866462780348906035998852913550468086410265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P03LogH3 = N3.frac (651110723058309377569739601719086381889746941415) (4508744992949604644200054732823251337953441883357) := rfl
  have hInt19 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4508744992949604644200054732823251337953441883357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1091033653828996862892625215369173292556069781207199770582710093617282053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3345406286615381282121 : Int) * (651110723058309377569739601719086381889746941415 : Int) * (1091033653828996862892625215369173292556069781207199770582710093617282053 : Int) = (2178229906201954687812908049985711823348955250123078242362200973941215 : Int) * 241981672402201349197129 * 4508744992949604644200054732823251337953441883357 := rfl
  have hBridge23 : ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH3) = N3.frac (2178229906201954687812908049985711823348955250123078242362200973941215) (1091033653828996862892625215369173292556069781207199770582710093617282053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1091033653828996862892625215369173292556069781207199770582710093617282053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5455168269144984314463126076845866462780348906035998852913550468086410265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1091033653828996862892625215369173292556069781207199770582710093617282053 + (2178229906201954687812908049985711823348955250123078242362200973941215 : Int) * 5) * (5455168269144984314463126076845866462780348906035998852913550468086410265 : Int) = (1101924803360006636331689755619101851672814557457815161794521098486988128 : Int) * 5 * 1091033653828996862892625215369173292556069781207199770582710093617282053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH3)) = N3.frac (1101924803360006636331689755619101851672814557457815161794521098486988128) (5455168269144984314463126076845866462780348906035998852913550468086410265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5455168269144984314463126076845866462780348906035998852913550468086410265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5455168269144984314463126076845866462780348906035998852913550468086410265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1101924803360006636331689755619101851672814557457815161794521098486988128 : Int) * 5455168269144984314463126076845866462780348906035998852913550468086410265 = (1101924803360006636331689755619101851672814557457815161794521098486988128 : Int) * 5455168269144984314463126076845866462780348906035998852913550468086410265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH3)) = q11EdgeS002G001082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P03LogY ^ 2) 2 3 q11EdgeS002G001082P03LogH3 q11EdgeS002G001082P03LogH2 q11EdgeS002G001082P03LogH3_exact hBridge32
theorem q11EdgeS002G001082P03LogH1_exact : hsum (q11EdgeS002G001082P03LogY ^ 2) 1 5 = q11EdgeS002G001082P03LogH1 := by
  have hBridge1 : q11EdgeS002G001082P03LogY = N3.frac (-57839487261) (491916326627) := rfl
  have hInt2 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57839487261 : Int) * (-57839487261 : Int) * (241981672402201349197129 : Int) = (3345406286615381282121 : Int) * 491916326627 * 491916326627 := rfl
  have hBridge6 : (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) = N3.frac (3345406286615381282121) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P03LogY ^ 2) = (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) := pow_two q11EdgeS002G001082P03LogY
  have hBridge8 : (q11EdgeS002G001082P03LogY ^ 2) = N3.frac (3345406286615381282121) (241981672402201349197129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P03LogH1 = N3.frac (1331109899496739304836475751757306817677488606324923079697071078745808814786670069400186491107649) (3960152223009376058325121992033463154227804001497875975773650183278555578767782082121560362387555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P03LogH2 = N3.frac (1101924803360006636331689755619101851672814557457815161794521098486988128) (5455168269144984314463126076845866462780348906035998852913550468086410265) := rfl
  have hInt19 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5455168269144984314463126076845866462780348906035998852913550468086410265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1320050741003125352775040664011154384742601333832625325257883394426185192922594027373853454129185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3345406286615381282121 : Int) * (1101924803360006636331689755619101851672814557457815161794521098486988128 : Int) * (1320050741003125352775040664011154384742601333832625325257883394426185192922594027373853454129185 : Int) = (3686386164537984020478362582050810978295757497432584813062561439874540621358680675444345659488 : Int) * 241981672402201349197129 * 5455168269144984314463126076845866462780348906035998852913550468086410265 := rfl
  have hBridge23 : ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH2) = N3.frac (3686386164537984020478362582050810978295757497432584813062561439874540621358680675444345659488) (1320050741003125352775040664011154384742601333832625325257883394426185192922594027373853454129185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1320050741003125352775040664011154384742601333832625325257883394426185192922594027373853454129185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3960152223009376058325121992033463154227804001497875975773650183278555578767782082121560362387555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1320050741003125352775040664011154384742601333832625325257883394426185192922594027373853454129185 + (3686386164537984020478362582050810978295757497432584813062561439874540621358680675444345659488 : Int) * 3) * (3960152223009376058325121992033463154227804001497875975773650183278555578767782082121560362387555 : Int) = (1331109899496739304836475751757306817677488606324923079697071078745808814786670069400186491107649 : Int) * 3 * 1320050741003125352775040664011154384742601333832625325257883394426185192922594027373853454129185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH2)) = N3.frac (1331109899496739304836475751757306817677488606324923079697071078745808814786670069400186491107649) (3960152223009376058325121992033463154227804001497875975773650183278555578767782082121560362387555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3960152223009376058325121992033463154227804001497875975773650183278555578767782082121560362387555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3960152223009376058325121992033463154227804001497875975773650183278555578767782082121560362387555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1331109899496739304836475751757306817677488606324923079697071078745808814786670069400186491107649 : Int) * 3960152223009376058325121992033463154227804001497875975773650183278555578767782082121560362387555 = (1331109899496739304836475751757306817677488606324923079697071078745808814786670069400186491107649 : Int) * 3960152223009376058325121992033463154227804001497875975773650183278555578767782082121560362387555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH2)) = q11EdgeS002G001082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P03LogY ^ 2) 1 4 q11EdgeS002G001082P03LogH2 q11EdgeS002G001082P03LogH1 q11EdgeS002G001082P03LogH2_exact hBridge32
theorem q11EdgeS002G001082P03LogH0_exact : hsum (q11EdgeS002G001082P03LogY ^ 2) 0 6 = q11EdgeS002G001082P03LogH0 := by
  have hBridge1 : q11EdgeS002G001082P03LogY = N3.frac (-57839487261) (491916326627) := rfl
  have hInt2 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57839487261 : Int) * (-57839487261 : Int) * (241981672402201349197129 : Int) = (3345406286615381282121 : Int) * 491916326627 * 491916326627 := rfl
  have hBridge6 : (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) = N3.frac (3345406286615381282121) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P03LogY ^ 2) = (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) := pow_two q11EdgeS002G001082P03LogY
  have hBridge8 : (q11EdgeS002G001082P03LogY ^ 2) = N3.frac (3345406286615381282121) (241981672402201349197129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P03LogH0 = N3.frac (320912453772352205804720917393531589092029817734371346087160179717435084520680130558363527393677486525106832565280457708) (319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P03LogH1 = N3.frac (1331109899496739304836475751757306817677488606324923079697071078745808814786670069400186491107649) (3960152223009376058325121992033463154227804001497875975773650183278555578767782082121560362387555) := rfl
  have hInt19 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3960152223009376058325121992033463154227804001497875975773650183278555578767782082121560362387555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3345406286615381282121 : Int) * (1331109899496739304836475751757306817677488606324923079697071078745808814786670069400186491107649 : Int) * (319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865 : Int) = (1484367808650786674499825022694878159550821697528374785108220385775239089956200060092668195777171626538647735683347843 : Int) * 241981672402201349197129 * 3960152223009376058325121992033463154227804001497875975773650183278555578767782082121560362387555 := rfl
  have hBridge23 : ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH1) = N3.frac (1484367808650786674499825022694878159550821697528374785108220385775239089956200060092668195777171626538647735683347843) (319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865 + (1484367808650786674499825022694878159550821697528374785108220385775239089956200060092668195777171626538647735683347843 : Int) * 1) * (319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865 : Int) = (320912453772352205804720917393531589092029817734371346087160179717435084520680130558363527393677486525106832565280457708 : Int) * 1 * 319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH1)) = N3.frac (320912453772352205804720917393531589092029817734371346087160179717435084520680130558363527393677486525106832565280457708) (319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (320912453772352205804720917393531589092029817734371346087160179717435084520680130558363527393677486525106832565280457708 : Int) * 319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865 = (320912453772352205804720917393531589092029817734371346087160179717435084520680130558363527393677486525106832565280457708 : Int) * 319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P03LogY ^ 2) * q11EdgeS002G001082P03LogH1)) = q11EdgeS002G001082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P03LogY ^ 2) 0 5 q11EdgeS002G001082P03LogH1 q11EdgeS002G001082P03LogH0 q11EdgeS002G001082P03LogH1_exact hBridge32
theorem q11EdgeS002G001082P03LogP0_exact : (q11EdgeS002G001082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P03LogP0 := by
  have hBridge1 : q11EdgeS002G001082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082P03LogP1_exact : (q11EdgeS002G001082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P03LogP1 := by
  have hBridge1 : q11EdgeS002G001082P03LogP1 = N3.frac (3345406286615381282121) (241981672402201349197129) := rfl
  have hBridge2 : q11EdgeS002G001082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P03LogY = N3.frac (-57839487261) (491916326627) := rfl
  have hInt4 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57839487261 : Int) * (-57839487261 : Int) * (241981672402201349197129 : Int) = (3345406286615381282121 : Int) * 491916326627 * 491916326627 := rfl
  have hBridge8 : (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) = N3.frac (3345406286615381282121) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P03LogY ^ 2) = (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) := pow_two q11EdgeS002G001082P03LogY
  have hBridge10 : (q11EdgeS002G001082P03LogY ^ 2) = N3.frac (3345406286615381282121) (241981672402201349197129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3345406286615381282121 : Int) * (241981672402201349197129 : Int) = (3345406286615381282121 : Int) * 1 * 241981672402201349197129 := rfl
  have hBridge15 : (q11EdgeS002G001082P03LogP0 * (q11EdgeS002G001082P03LogY ^ 2)) = N3.frac (3345406286615381282121) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3345406286615381282121 : Int) * 241981672402201349197129 = (3345406286615381282121 : Int) * 241981672402201349197129 := rfl
  have hBridge19 : (q11EdgeS002G001082P03LogP0 * (q11EdgeS002G001082P03LogY ^ 2)) = q11EdgeS002G001082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P03LogY ^ 2) 0 q11EdgeS002G001082P03LogP0 q11EdgeS002G001082P03LogP1 q11EdgeS002G001082P03LogP0_exact hBridge19
theorem q11EdgeS002G001082P03LogP2_exact : (q11EdgeS002G001082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P03LogP2 := by
  have hBridge1 : q11EdgeS002G001082P03LogP2 = N3.frac (11191743222525714615367359747596885794258641) (58555129778566294080520191335366900492901842641) := rfl
  have hBridge2 : q11EdgeS002G001082P03LogP1 = N3.frac (3345406286615381282121) (241981672402201349197129) := rfl
  have hBridge3 : q11EdgeS002G001082P03LogY = N3.frac (-57839487261) (491916326627) := rfl
  have hInt4 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57839487261 : Int) * (-57839487261 : Int) * (241981672402201349197129 : Int) = (3345406286615381282121 : Int) * 491916326627 * 491916326627 := rfl
  have hBridge8 : (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) = N3.frac (3345406286615381282121) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P03LogY ^ 2) = (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) := pow_two q11EdgeS002G001082P03LogY
  have hBridge10 : (q11EdgeS002G001082P03LogY ^ 2) = N3.frac (3345406286615381282121) (241981672402201349197129) := hBridge9.trans hBridge8
  have hInt11 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58555129778566294080520191335366900492901842641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3345406286615381282121 : Int) * (3345406286615381282121 : Int) * (58555129778566294080520191335366900492901842641 : Int) = (11191743222525714615367359747596885794258641 : Int) * 241981672402201349197129 * 241981672402201349197129 := rfl
  have hBridge15 : (q11EdgeS002G001082P03LogP1 * (q11EdgeS002G001082P03LogY ^ 2)) = N3.frac (11191743222525714615367359747596885794258641) (58555129778566294080520191335366900492901842641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58555129778566294080520191335366900492901842641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58555129778566294080520191335366900492901842641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11191743222525714615367359747596885794258641 : Int) * 58555129778566294080520191335366900492901842641 = (11191743222525714615367359747596885794258641 : Int) * 58555129778566294080520191335366900492901842641 := rfl
  have hBridge19 : (q11EdgeS002G001082P03LogP1 * (q11EdgeS002G001082P03LogY ^ 2)) = q11EdgeS002G001082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P03LogY ^ 2) 1 q11EdgeS002G001082P03LogP1 q11EdgeS002G001082P03LogP2 q11EdgeS002G001082P03LogP1_exact hBridge19
theorem q11EdgeS002G001082P03LogP3_exact : (q11EdgeS002G001082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P03LogP3 := by
  have hBridge1 : q11EdgeS002G001082P03LogP3 = N3.frac (37440928134822611764338923966730509341027778839955019919263057561) (14169268231545413803800327472326925877351555600093503514061170046977689) := rfl
  have hBridge2 : q11EdgeS002G001082P03LogP2 = N3.frac (11191743222525714615367359747596885794258641) (58555129778566294080520191335366900492901842641) := rfl
  have hBridge3 : q11EdgeS002G001082P03LogY = N3.frac (-57839487261) (491916326627) := rfl
  have hInt4 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57839487261 : Int) * (-57839487261 : Int) * (241981672402201349197129 : Int) = (3345406286615381282121 : Int) * 491916326627 * 491916326627 := rfl
  have hBridge8 : (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) = N3.frac (3345406286615381282121) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P03LogY ^ 2) = (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) := pow_two q11EdgeS002G001082P03LogY
  have hBridge10 : (q11EdgeS002G001082P03LogY ^ 2) = N3.frac (3345406286615381282121) (241981672402201349197129) := hBridge9.trans hBridge8
  have hInt11 : (58555129778566294080520191335366900492901842641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14169268231545413803800327472326925877351555600093503514061170046977689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11191743222525714615367359747596885794258641 : Int) * (3345406286615381282121 : Int) * (14169268231545413803800327472326925877351555600093503514061170046977689 : Int) = (37440928134822611764338923966730509341027778839955019919263057561 : Int) * 58555129778566294080520191335366900492901842641 * 241981672402201349197129 := rfl
  have hBridge15 : (q11EdgeS002G001082P03LogP2 * (q11EdgeS002G001082P03LogY ^ 2)) = N3.frac (37440928134822611764338923966730509341027778839955019919263057561) (14169268231545413803800327472326925877351555600093503514061170046977689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14169268231545413803800327472326925877351555600093503514061170046977689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14169268231545413803800327472326925877351555600093503514061170046977689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37440928134822611764338923966730509341027778839955019919263057561 : Int) * 14169268231545413803800327472326925877351555600093503514061170046977689 = (37440928134822611764338923966730509341027778839955019919263057561 : Int) * 14169268231545413803800327472326925877351555600093503514061170046977689 := rfl
  have hBridge19 : (q11EdgeS002G001082P03LogP2 * (q11EdgeS002G001082P03LogY ^ 2)) = q11EdgeS002G001082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P03LogY ^ 2) 2 q11EdgeS002G001082P03LogP2 q11EdgeS002G001082P03LogP3 q11EdgeS002G001082P03LogP2_exact hBridge19
theorem q11EdgeS002G001082P03LogP4_exact : (q11EdgeS002G001082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P03LogP4 := by
  have hBridge1 : q11EdgeS002G001082P03LogP4 = N3.frac (125255116358950267250764346847217005754088205018572352965566199472035422713358803166881) (3428703223384741176039066659769232168162600867097728117552943881626455046552192278893125854881) := rfl
  have hBridge2 : q11EdgeS002G001082P03LogP3 = N3.frac (37440928134822611764338923966730509341027778839955019919263057561) (14169268231545413803800327472326925877351555600093503514061170046977689) := rfl
  have hBridge3 : q11EdgeS002G001082P03LogY = N3.frac (-57839487261) (491916326627) := rfl
  have hInt4 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57839487261 : Int) * (-57839487261 : Int) * (241981672402201349197129 : Int) = (3345406286615381282121 : Int) * 491916326627 * 491916326627 := rfl
  have hBridge8 : (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) = N3.frac (3345406286615381282121) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P03LogY ^ 2) = (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) := pow_two q11EdgeS002G001082P03LogY
  have hBridge10 : (q11EdgeS002G001082P03LogY ^ 2) = N3.frac (3345406286615381282121) (241981672402201349197129) := hBridge9.trans hBridge8
  have hInt11 : (14169268231545413803800327472326925877351555600093503514061170046977689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3428703223384741176039066659769232168162600867097728117552943881626455046552192278893125854881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37440928134822611764338923966730509341027778839955019919263057561 : Int) * (3345406286615381282121 : Int) * (3428703223384741176039066659769232168162600867097728117552943881626455046552192278893125854881 : Int) = (125255116358950267250764346847217005754088205018572352965566199472035422713358803166881 : Int) * 14169268231545413803800327472326925877351555600093503514061170046977689 * 241981672402201349197129 := rfl
  have hBridge15 : (q11EdgeS002G001082P03LogP3 * (q11EdgeS002G001082P03LogY ^ 2)) = N3.frac (125255116358950267250764346847217005754088205018572352965566199472035422713358803166881) (3428703223384741176039066659769232168162600867097728117552943881626455046552192278893125854881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3428703223384741176039066659769232168162600867097728117552943881626455046552192278893125854881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3428703223384741176039066659769232168162600867097728117552943881626455046552192278893125854881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125255116358950267250764346847217005754088205018572352965566199472035422713358803166881 : Int) * 3428703223384741176039066659769232168162600867097728117552943881626455046552192278893125854881 = (125255116358950267250764346847217005754088205018572352965566199472035422713358803166881 : Int) * 3428703223384741176039066659769232168162600867097728117552943881626455046552192278893125854881 := rfl
  have hBridge19 : (q11EdgeS002G001082P03LogP3 * (q11EdgeS002G001082P03LogY ^ 2)) = q11EdgeS002G001082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P03LogY ^ 2) 3 q11EdgeS002G001082P03LogP3 q11EdgeS002G001082P03LogP4 q11EdgeS002G001082P03LogP3_exact hBridge19
theorem q11EdgeS002G001082P03LogP5_exact : (q11EdgeS002G001082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P03LogP5 := by
  have hBridge1 : q11EdgeS002G001082P03LogP5 = N3.frac (419029253697973310519272840961815014235900396369254130398468466447831068755740108002795349381103304904634601) (829683340165458231507067772391783664759685703991799925459875219043272325794088131164339894020520298437839441115836649) := rfl
  have hBridge2 : q11EdgeS002G001082P03LogP4 = N3.frac (125255116358950267250764346847217005754088205018572352965566199472035422713358803166881) (3428703223384741176039066659769232168162600867097728117552943881626455046552192278893125854881) := rfl
  have hBridge3 : q11EdgeS002G001082P03LogY = N3.frac (-57839487261) (491916326627) := rfl
  have hInt4 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57839487261 : Int) * (-57839487261 : Int) * (241981672402201349197129 : Int) = (3345406286615381282121 : Int) * 491916326627 * 491916326627 := rfl
  have hBridge8 : (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) = N3.frac (3345406286615381282121) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P03LogY ^ 2) = (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) := pow_two q11EdgeS002G001082P03LogY
  have hBridge10 : (q11EdgeS002G001082P03LogY ^ 2) = N3.frac (3345406286615381282121) (241981672402201349197129) := hBridge9.trans hBridge8
  have hInt11 : (3428703223384741176039066659769232168162600867097728117552943881626455046552192278893125854881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (829683340165458231507067772391783664759685703991799925459875219043272325794088131164339894020520298437839441115836649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125255116358950267250764346847217005754088205018572352965566199472035422713358803166881 : Int) * (3345406286615381282121 : Int) * (829683340165458231507067772391783664759685703991799925459875219043272325794088131164339894020520298437839441115836649 : Int) = (419029253697973310519272840961815014235900396369254130398468466447831068755740108002795349381103304904634601 : Int) * 3428703223384741176039066659769232168162600867097728117552943881626455046552192278893125854881 * 241981672402201349197129 := rfl
  have hBridge15 : (q11EdgeS002G001082P03LogP4 * (q11EdgeS002G001082P03LogY ^ 2)) = N3.frac (419029253697973310519272840961815014235900396369254130398468466447831068755740108002795349381103304904634601) (829683340165458231507067772391783664759685703991799925459875219043272325794088131164339894020520298437839441115836649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (829683340165458231507067772391783664759685703991799925459875219043272325794088131164339894020520298437839441115836649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (829683340165458231507067772391783664759685703991799925459875219043272325794088131164339894020520298437839441115836649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (419029253697973310519272840961815014235900396369254130398468466447831068755740108002795349381103304904634601 : Int) * 829683340165458231507067772391783664759685703991799925459875219043272325794088131164339894020520298437839441115836649 = (419029253697973310519272840961815014235900396369254130398468466447831068755740108002795349381103304904634601 : Int) * 829683340165458231507067772391783664759685703991799925459875219043272325794088131164339894020520298437839441115836649 := rfl
  have hBridge19 : (q11EdgeS002G001082P03LogP4 * (q11EdgeS002G001082P03LogY ^ 2)) = q11EdgeS002G001082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P03LogY ^ 2) 4 q11EdgeS002G001082P03LogP4 q11EdgeS002G001082P03LogP5 q11EdgeS002G001082P03LogP4_exact hBridge19
theorem q11EdgeS002G001082P03LogP6_exact : (q11EdgeS002G001082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P03LogP6 := by
  have hBridge1 : q11EdgeS002G001082P03LogP6 = N3.frac (1401823099596951417858269882629323211745656523147310598031063792536438593979006109545395519232132420597458720340266314398399268721) (200768162217482098327171170459452827069993334232762093264184672515718063723836534558033247222037549403792832710708459776845544679163263780721) := rfl
  have hBridge2 : q11EdgeS002G001082P03LogP5 = N3.frac (419029253697973310519272840961815014235900396369254130398468466447831068755740108002795349381103304904634601) (829683340165458231507067772391783664759685703991799925459875219043272325794088131164339894020520298437839441115836649) := rfl
  have hBridge3 : q11EdgeS002G001082P03LogY = N3.frac (-57839487261) (491916326627) := rfl
  have hInt4 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57839487261 : Int) * (-57839487261 : Int) * (241981672402201349197129 : Int) = (3345406286615381282121 : Int) * 491916326627 * 491916326627 := rfl
  have hBridge8 : (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) = N3.frac (3345406286615381282121) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P03LogY ^ 2) = (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) := pow_two q11EdgeS002G001082P03LogY
  have hBridge10 : (q11EdgeS002G001082P03LogY ^ 2) = N3.frac (3345406286615381282121) (241981672402201349197129) := hBridge9.trans hBridge8
  have hInt11 : (829683340165458231507067772391783664759685703991799925459875219043272325794088131164339894020520298437839441115836649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (200768162217482098327171170459452827069993334232762093264184672515718063723836534558033247222037549403792832710708459776845544679163263780721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (419029253697973310519272840961815014235900396369254130398468466447831068755740108002795349381103304904634601 : Int) * (3345406286615381282121 : Int) * (200768162217482098327171170459452827069993334232762093264184672515718063723836534558033247222037549403792832710708459776845544679163263780721 : Int) = (1401823099596951417858269882629323211745656523147310598031063792536438593979006109545395519232132420597458720340266314398399268721 : Int) * 829683340165458231507067772391783664759685703991799925459875219043272325794088131164339894020520298437839441115836649 * 241981672402201349197129 := rfl
  have hBridge15 : (q11EdgeS002G001082P03LogP5 * (q11EdgeS002G001082P03LogY ^ 2)) = N3.frac (1401823099596951417858269882629323211745656523147310598031063792536438593979006109545395519232132420597458720340266314398399268721) (200768162217482098327171170459452827069993334232762093264184672515718063723836534558033247222037549403792832710708459776845544679163263780721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (200768162217482098327171170459452827069993334232762093264184672515718063723836534558033247222037549403792832710708459776845544679163263780721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (200768162217482098327171170459452827069993334232762093264184672515718063723836534558033247222037549403792832710708459776845544679163263780721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1401823099596951417858269882629323211745656523147310598031063792536438593979006109545395519232132420597458720340266314398399268721 : Int) * 200768162217482098327171170459452827069993334232762093264184672515718063723836534558033247222037549403792832710708459776845544679163263780721 = (1401823099596951417858269882629323211745656523147310598031063792536438593979006109545395519232132420597458720340266314398399268721 : Int) * 200768162217482098327171170459452827069993334232762093264184672515718063723836534558033247222037549403792832710708459776845544679163263780721 := rfl
  have hBridge19 : (q11EdgeS002G001082P03LogP5 * (q11EdgeS002G001082P03LogY ^ 2)) = q11EdgeS002G001082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P03LogY ^ 2) 5 q11EdgeS002G001082P03LogP5 q11EdgeS002G001082P03LogP6 q11EdgeS002G001082P03LogP5_exact hBridge19
def q11EdgeS002G001082P03LogPositive : QI := ⟨((39515132745 : Rat) / 34359738368), ((632242123923 : Rat) / 549755813888)⟩
theorem q11EdgeS002G001082P03LogPositive_exact : logPos q11EdgeS002G001082P03LogArgument q11EdgeS002G001082P03LogK = q11EdgeS002G001082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082P03LogArgument q11EdgeS002G001082P03LogK q11EdgeS002G001082P03LogDown q11EdgeS002G001082P03LogUp q11EdgeS002G001082P03LogY q11EdgeS002G001082P03LogH0 q11EdgeS002G001082P03LogP6 q11EdgeS002G001082P03LogPositive
    q11EdgeS002G001082P03LogDown_exact q11EdgeS002G001082P03LogUp_exact q11EdgeS002G001082P03LogY_exact q11EdgeS002G001082P03LogH0_exact q11EdgeS002G001082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P03LogDown = N3.frac (217038419683) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G001082P03LogUp = N3.frac (868153678733) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082P03LogY = N3.frac (-57839487261) (491916326627) := rfl
  have hBridge7 : q11EdgeS002G001082P03LogH0 = N3.frac (320912453772352205804720917393531589092029817734371346087160179717435084520680130558363527393677486525106832565280457708) (319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865) := rfl
  have hBridge8 : q11EdgeS002G001082P03LogP6 = N3.frac (1401823099596951417858269882629323211745656523147310598031063792536438593979006109545395519232132420597458720340266314398399268721) (200768162217482098327171170459452827069993334232762093264184672515718063723836534558033247222037549403792832710708459776845544679163263780721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (217038419683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217038419682 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (491916326627 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491916326626 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-57839487261 : Int) * 1 < (0 : Int) * 491916326627 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57839487260 rfl
  have hBridge16 : q11EdgeS002G001082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G001082P03LogY) = N3.frac (57839487261) (491916326627) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57839487261) (491916326627))
  have hInt18 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157131890668757581358765265121417249304343719557276685596929379101918105146960326496052654831910258536230221583266598233166543875355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-57839487261 : Int) * (320912453772352205804720917393531589092029817734371346087160179717435084520680130558363527393677486525106832565280457708 : Int) * (157131890668757581358765265121417249304343719557276685596929379101918105146960326496052654831910258536230221583266598233166543875355 : Int) = (-18561411781862216801647405755243403671089545199479323353851723410433057150728336702486284059693633513811415798823598984494115257788 : Int) * 491916326627 * 319428085963701419130221092370836710932478996036842971302051959331659845430723930498270859197900314898568184829597109865 := rfl
  have hBridge22 : (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogH0) = N3.frac (-18561411781862216801647405755243403671089545199479323353851723410433057150728336702486284059693633513811415798823598984494115257788) (157131890668757581358765265121417249304343719557276685596929379101918105146960326496052654831910258536230221583266598233166543875355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157131890668757581358765265121417249304343719557276685596929379101918105146960326496052654831910258536230221583266598233166543875355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157131890668757581358765265121417249304343719557276685596929379101918105146960326496052654831910258536230221583266598233166543875355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18561411781862216801647405755243403671089545199479323353851723410433057150728336702486284059693633513811415798823598984494115257788 : Int) * (157131890668757581358765265121417249304343719557276685596929379101918105146960326496052654831910258536230221583266598233166543875355 : Int) = (-37122823563724433603294811510486807342179090398958646707703446820866114301456673404972568119387267027622831597647197968988230515576 : Int) * 1 * 157131890668757581358765265121417249304343719557276685596929379101918105146960326496052654831910258536230221583266598233166543875355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogH0)) = N3.frac (-37122823563724433603294811510486807342179090398958646707703446820866114301456673404972568119387267027622831597647197968988230515576) (157131890668757581358765265121417249304343719557276685596929379101918105146960326496052654831910258536230221583266598233166543875355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (200768162217482098327171170459452827069993334232762093264184672515718063723836534558033247222037549403792832710708459776845544679163263780721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98761136861677444490234063796670090540661388393156178314528903966088996826218772659205255927201263544974804208362432500158844488124997987016510341558067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57839487261 : Int) * (1401823099596951417858269882629323211745656523147310598031063792536438593979006109545395519232132420597458720340266314398399268721 : Int) * (98761136861677444490234063796670090540661388393156178314528903966088996826218772659205255927201263544974804208362432500158844488124997987016510341558067 : Int) = (81080729311313405767649288779838705090814506042660422961228005910689686934757475174492074635833403643011807664094195076993635381979995263181 : Int) * 491916326627 * 200768162217482098327171170459452827069993334232762093264184672515718063723836534558033247222037549403792832710708459776845544679163263780721 := rfl
  have hBridge32 : ((-q11EdgeS002G001082P03LogY) * q11EdgeS002G001082P03LogP6) = N3.frac (81080729311313405767649288779838705090814506042660422961228005910689686934757475174492074635833403643011807664094195076993635381979995263181) (98761136861677444490234063796670090540661388393156178314528903966088996826218772659205255927201263544974804208362432500158844488124997987016510341558067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (491916326627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-57839487261 : Int) * (-57839487261 : Int) * (241981672402201349197129 : Int) = (3345406286615381282121 : Int) * 491916326627 * 491916326627 := rfl
  have hBridge37 : (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) = N3.frac (3345406286615381282121) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G001082P03LogY ^ 2) = (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogY) := pow_two q11EdgeS002G001082P03LogY
  have hBridge39 : (q11EdgeS002G001082P03LogY ^ 2) = N3.frac (3345406286615381282121) (241981672402201349197129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 241981672402201349197129 - (3345406286615381282121 : Int) * 1) * (241981672402201349197129 : Int) = (238636266115585967915008 : Int) * 1 * 241981672402201349197129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G001082P03LogY ^ 2)) = N3.frac (238636266115585967915008) (241981672402201349197129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (98761136861677444490234063796670090540661388393156178314528903966088996826218772659205255927201263544974804208362432500158844488124997987016510341558067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (241981672402201349197129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (97395760199674788955611709054669202859665339468156057030079958001352857399859601601729447510300685616478761240389780841376999357357237886867761354768384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (238636266115585967915008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (81080729311313405767649288779838705090814506042660422961228005910689686934757475174492074635833403643011807664094195076993635381979995263181 : Int) * 241981672402201349197129 * (97395760199674788955611709054669202859665339468156057030079958001352857399859601601729447510300685616478761240389780841376999357357237886867761354768384 : Int) = (81080729311313405767649288779838705090814506042660422961228005910689686934757475174492074635833403643011807664094195076993635381979995263181 : Int) * 98761136861677444490234063796670090540661388393156178314528903966088996826218772659205255927201263544974804208362432500158844488124997987016510341558067 * (238636266115585967915008 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G001082P03LogY) * q11EdgeS002G001082P03LogP6) / ((1 : Rat) - (q11EdgeS002G001082P03LogY ^ 2))) = N3.frac (81080729311313405767649288779838705090814506042660422961228005910689686934757475174492074635833403643011807664094195076993635381979995263181) (97395760199674788955611709054669202859665339468156057030079958001352857399859601601729447510300685616478761240389780841376999357357237886867761354768384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (97395760199674788955611709054669202859665339468156057030079958001352857399859601601729447510300685616478761240389780841376999357357237886867761354768384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (48697880099837394477805854527334601429832669734078028515039979000676428699929800800864723755150342808239380620194890420688499678678618943433880677384192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (81080729311313405767649288779838705090814506042660422961228005910689686934757475174492074635833403643011807664094195076993635381979995263181 : Int) * (48697880099837394477805854527334601429832669734078028515039979000676428699929800800864723755150342808239380620194890420688499678678618943433880677384192 : Int) = (81080729311313405767649288779838705090814506042660422961228005910689686934757475174492074635833403643011807664094195076993635381979995263181 : Int) * 1 * 97395760199674788955611709054669202859665339468156057030079958001352857399859601601729447510300685616478761240389780841376999357357237886867761354768384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G001082P03LogY) * q11EdgeS002G001082P03LogP6) / ((1 : Rat) - (q11EdgeS002G001082P03LogY ^ 2)))) = N3.frac (81080729311313405767649288779838705090814506042660422961228005910689686934757475174492074635833403643011807664094195076993635381979995263181) (48697880099837394477805854527334601429832669734078028515039979000676428699929800800864723755150342808239380620194890420688499678678618943433880677384192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G001082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G001082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G001082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G001082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((868153678733 : Int) * 274877906944 - (217038419683 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G001082P03LogUp - q11EdgeS002G001082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (868153678732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (217038419683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (868153678732 : Int) = (1 : Int) * 1099511627776 * (217038419683 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G001082P03LogUp - q11EdgeS002G001082P03LogDown) / q11EdgeS002G001082P03LogDown) = N3.frac (1) (868153678732) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (157131890668757581358765265121417249304343719557276685596929379101918105146960326496052654831910258536230221583266598233166543875355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (48697880099837394477805854527334601429832669734078028515039979000676428699929800800864723755150342808239380620194890420688499678678618943433880677384192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-37122823563724433603294811510486807342179090398958646707703446820866114301456673404972568119387267027622831597647197968988230515576 : Int) * 48697880099837394477805854527334601429832669734078028515039979000676428699929800800864723755150342808239380620194890420688499678678618943433880677384192 - (81080729311313405767649288779838705090814506042660422961228005910689686934757475174492074635833403643011807664094195076993635381979995263181 : Int) * 157131890668757581358765265121417249304343719557276685596929379101918105146960326496052654831910258536230221583266598233166543875355) * (18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920 : Int) = (-4429426001488660771488032880718986607882702698489925785944524315416414312062625514408691681594891611188155713136882965243402927489752266714933972970406989 : Int) * 157131890668757581358765265121417249304343719557276685596929379101918105146960326496052654831910258536230221583266598233166543875355 * 48697880099837394477805854527334601429832669734078028515039979000676428699929800800864723755150342808239380620194890420688499678678618943433880677384192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P03LogY) * q11EdgeS002G001082P03LogP6) / ((1 : Rat) - (q11EdgeS002G001082P03LogY ^ 2))))) = N3.frac (-4429426001488660771488032880718986607882702698489925785944524315416414312062625514408691681594891611188155713136882965243402927489752266714933972970406989) (18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G001082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1788013824313869178195500754644758372353132042657856080845870200658838753649995165665904869626320074193206933858397751995570409421088055917934804992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4429426001488660771488032880718986607882702698489925785944524315416414312062625514408691681594891611188155713136882965243402927489752266714933972970406989 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920) * (1788013824313869178195500754644758372353132042657856080845870200658838753649995165665904869626320074193206933858397751995570409421088055917934804992000000000000000000000 : Int) = (2056290500846550834093898533145830444781780831154208716792260921876599943786799073437494047465358476345025294535927415194597492871747088289646081438585719802215756091203 : Int) * 18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P03LogY) * q11EdgeS002G001082P03LogP6) / ((1 : Rat) - (q11EdgeS002G001082P03LogY ^ 2))))) + ((q11EdgeS002G001082P03LogK : Rat) * L2.lo)) = N3.frac (2056290500846550834093898533145830444781780831154208716792260921876599943786799073437494047465358476345025294535927415194597492871747088289646081438585719802215756091203) (1788013824313869178195500754644758372353132042657856080845870200658838753649995165665904869626320074193206933858397751995570409421088055917934804992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (157131890668757581358765265121417249304343719557276685596929379101918105146960326496052654831910258536230221583266598233166543875355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (48697880099837394477805854527334601429832669734078028515039979000676428699929800800864723755150342808239380620194890420688499678678618943433880677384192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-37122823563724433603294811510486807342179090398958646707703446820866114301456673404972568119387267027622831597647197968988230515576 : Int) * 48697880099837394477805854527334601429832669734078028515039979000676428699929800800864723755150342808239380620194890420688499678678618943433880677384192 + (81080729311313405767649288779838705090814506042660422961228005910689686934757475174492074635833403643011807664094195076993635381979995263181 : Int) * 157131890668757581358765265121417249304343719557276685596929379101918105146960326496052654831910258536230221583266598233166543875355) * (18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920 : Int) = (-4429426001426228609918321558277896655522226895569998616291675789736268747511394455468928425710532713718563992331763873342050397280467167470809376617757619 : Int) * 157131890668757581358765265121417249304343719557276685596929379101918105146960326496052654831910258536230221583266598233166543875355 * 48697880099837394477805854527334601429832669734078028515039979000676428699929800800864723755150342808239380620194890420688499678678618943433880677384192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P03LogY) * q11EdgeS002G001082P03LogP6) / ((1 : Rat) - (q11EdgeS002G001082P03LogY ^ 2))))) = N3.frac (-4429426001426228609918321558277896655522226895569998616291675789736268747511394455468928425710532713718563992331763873342050397280467167470809376617757619) (18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (868153678732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4429426001426228609918321558277896655522226895569998616291675789736268747511394455468928425710532713718563992331763873342050397280467167470809376617757619 : Int) * 868153678732 + (1 : Int) * 18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920) * (18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920 : Int) = (-4429426001404632567307730794089482061709834685812160695451947822905481998030936083869680941675011804099459002327923437091587569112127273439897414205275059 : Int) * 18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920 * 868153678732 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P03LogY) * q11EdgeS002G001082P03LogP6) / ((1 : Rat) - (q11EdgeS002G001082P03LogY ^ 2))))) + ((q11EdgeS002G001082P03LogUp - q11EdgeS002G001082P03LogDown) / q11EdgeS002G001082P03LogDown)) = N3.frac (-4429426001404632567307730794089482061709834685812160695451947822905481998030936083869680941675011804099459002327923437091587569112127273439897414205275059) (18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G001082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1788013824313869178195500754644758372353132042657856080845870200658838753649995165665904869626320074193206933858397751995570409421088055917934804992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4429426001404632567307730794089482061709834685812160695451947822905481998030936083869680941675011804099459002327923437091587569112127273439897414205275059 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920) * (1788013824313869178195500754644758372353132042657856080845870200658838753649995165665904869626320074193206933858397751995570409421088055917934804992000000000000000000000 : Int) = (2056290500854564388115523999903259504756525486826645691660419991720480825667394301095721165959280304968354700139376787687784413176539021244335746614759355913136098357437 : Int) * 18748683838437396873955253993023821550485577847620040978290391915260425049472973308332918645732881981172161538775032811965072376291268293222044060792913920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P03LogY) * q11EdgeS002G001082P03LogP6) / ((1 : Rat) - (q11EdgeS002G001082P03LogY ^ 2))))) + ((q11EdgeS002G001082P03LogUp - q11EdgeS002G001082P03LogDown) / q11EdgeS002G001082P03LogDown)) + ((q11EdgeS002G001082P03LogK : Rat) * L2.hi)) = N3.frac (2056290500854564388115523999903259504756525486826645691660419991720480825667394301095721165959280304968354700139376787687784413176539021244335746614759355913136098357437) (1788013824313869178195500754644758372353132042657856080845870200658838753649995165665904869626320074193206933858397751995570409421088055917934804992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1788013824313869178195500754644758372353132042657856080845870200658838753649995165665904869626320074193206933858397751995570409421088055917934804992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1264484247840 : Int) * 1788013824313869178195500754644758372353132042657856080845870200658838753649995165665904869626320074193206933858397751995570409421088055917934804992000000000000000000000 ≤ (2056290500846550834093898533145830444781780831154208716792260921876599943786799073437494047465358476345025294535927415194597492871747088289646081438585719802215756091203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1072641719016193999821045465821104942016298218146579801493178940416355059219732116516304414187687997682680294730377019957817624539498113013047337762882751393197644054528 rfl
  have hInt115 : (2056290500846550834093898533145830444781780831154208716792260921876599943786799073437494047465358476345025294535927415194597492871747088289646081438585719802215756091203 : Int) * 1099511627776 < ((1264484247840 : Int)+1) * 1788013824313869178195500754644758372353132042657856080845870200658838753649995165665904869626320074193206933858397751995570409421088055917934804992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 715372105297675178374455288823653430336833824511276279352691260242483694430263049149600455438632076510526639128020732037752784881589942904887467229117248606802355945471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P03LogY) * q11EdgeS002G001082P03LogP6) / ((1 : Rat) - (q11EdgeS002G001082P03LogY ^ 2))))) + ((q11EdgeS002G001082P03LogK : Rat) * L2.lo))) = N3.frac (1264484247840) 1099511627776 := root129_rdn_cert (1264484247840 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1788013824313869178195500754644758372353132042657856080845870200658838753649995165665904869626320074193206933858397751995570409421088055917934804992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1264484247846 : Int)-1) * 1788013824313869178195500754644758372353132042657856080845870200658838753649995165665904869626320074193206933858397751995570409421088055917934804992000000000000000000000 < (2056290500854564388115523999903259504756525486826645691660419991720480825667394301095721165959280304968354700139376787687784413176539021244335746614759355913136098357437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943568424035176168720143966274338888608448098916081273807370566701804121244351941744803417791511550411800735828098474134129833438348844202469764337602366011195745370111 rfl
  have hInt119 : (2056290500854564388115523999903259504756525486826645691660419991720480825667394301095721165959280304968354700139376787687784413176539021244335746614759355913136098357437 : Int) * 1099511627776 ≤ (1264484247846 : Int) * 1788013824313869178195500754644758372353132042657856080845870200658838753649995165665904869626320074193206933858397751995570409421088055917934804992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 844445400278693009475356788370419483744683943741774807038499633957034632405643223921101451834808523781406198030299277861440575982739211715465040654397633988804254629888 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P03LogY) * q11EdgeS002G001082P03LogP6) / ((1 : Rat) - (q11EdgeS002G001082P03LogY ^ 2))))) + ((q11EdgeS002G001082P03LogUp - q11EdgeS002G001082P03LogDown) / q11EdgeS002G001082P03LogDown)) + ((q11EdgeS002G001082P03LogK : Rat) * L2.hi))) = N3.frac (1264484247846) 1099511627776 := root129_rup_cert (1264484247846 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G001082P03LogPositive.lo = N3.frac (39515132745) (34359738368) := rfl
  have hBridge122 : q11EdgeS002G001082P03LogPositive.hi = N3.frac (632242123923) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1264484247840 : Int) * 34359738368 = (39515132745 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P03LogY) * q11EdgeS002G001082P03LogP6) / ((1 : Rat) - (q11EdgeS002G001082P03LogY ^ 2))))) + ((q11EdgeS002G001082P03LogK : Rat) * L2.lo))) = q11EdgeS002G001082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1264484247846 : Int) * 549755813888 = (632242123923 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G001082P03LogY * q11EdgeS002G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P03LogY) * q11EdgeS002G001082P03LogP6) / ((1 : Rat) - (q11EdgeS002G001082P03LogY ^ 2))))) + ((q11EdgeS002G001082P03LogUp - q11EdgeS002G001082P03LogDown) / q11EdgeS002G001082P03LogDown)) + ((q11EdgeS002G001082P03LogK : Rat) * L2.hi))) = q11EdgeS002G001082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G001082P03LogValue : QI := ⟨((39515132745 : Rat) / 34359738368), ((632242123923 : Rat) / 549755813888)⟩
theorem q11EdgeS002G001082P03LogValue_exact : logI q11EdgeS002G001082P03LogArgument = q11EdgeS002G001082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082P03LogArgument q11EdgeS002G001082P03LogK q11EdgeS002G001082P03LogPositive q11EdgeS002G001082P03LogValue q11EdgeS002G001082P03LogK_exact q11EdgeS002G001082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P03LogArgument = N3.frac (4973624504049520476312569300778814941495121) (1574766688306805927808094783054779001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1574766688306805927808094783054779001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1574766688306805927808094783054779001562499 rfl
  have hInt7 : (0 : Int) * 1574766688306805927808094783054779001562500 < (4973624504049520476312569300778814941495121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4973624504049520476312569300778814941495120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P03LogPositive.lo = N3.frac (39515132745) (34359738368) := rfl
  have hBridge10 : q11EdgeS002G001082P03LogPositive.hi = N3.frac (632242123923) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G001082P03LogValue.lo = N3.frac (39515132745) (34359738368) := rfl
  have hBridge12 : q11EdgeS002G001082P03LogValue.hi = N3.frac (632242123923) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39515132745 : Int) * 34359738368 = (39515132745 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS002G001082P03LogPositive.lo = q11EdgeS002G001082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (632242123923 : Int) * 549755813888 = (632242123923 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G001082P03LogPositive.hi = q11EdgeS002G001082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082P03AtanMagnitude : Rat := ((2222953781448386821239 : Rat) / 179167490337500000000)
def q11EdgeS002G001082P03AtanReduced : Rat := ((179167490337500000000 : Rat) / 2222953781448386821239)
def q11EdgeS002G001082P03AtanRatio : Rat := ((179167490337500000000 : Rat) / 2222953781448386821239)
def q11EdgeS002G001082P03AtanDown : Rat := ((44309679443 : Rat) / 549755813888)
def q11EdgeS002G001082P03AtanUp : Rat := ((88619358887 : Rat) / 1099511627776)
def q11EdgeS002G001082P03AtanIndex : Nat := 0
theorem q11EdgeS002G001082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082P03AtanArgument = q11EdgeS002G001082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082P03AtanArgument = N3.frac (2222953781448386821239) (179167490337500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (179167490337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179167490337499999999 rfl
  have hInt5 : (0 : Int) * 179167490337500000000 ≤ (2222953781448386821239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2222953781448386821239 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082P03AtanMagnitude = N3.frac (2222953781448386821239) (179167490337500000000) := rfl
  have hInt8 : (179167490337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (179167490337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2222953781448386821239 : Int) * 179167490337500000000 = (2222953781448386821239 : Int) * 179167490337500000000 := rfl
  have hBridge11 : q11EdgeS002G001082P03AtanArgument = q11EdgeS002G001082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082P03AtanMagnitude = q11EdgeS002G001082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G001082P03AtanMagnitude = N3.frac (2222953781448386821239) (179167490337500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (179167490337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179167490337499999999 rfl
  have hInt5 : (1 : Int) * 179167490337500000000 < (2222953781448386821239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2043786291110886821238 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (179167490337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2222953781448386821239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2222953781448386821239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 179167490337500000000 * (2222953781448386821239 : Int) = (179167490337500000000 : Int) * 1 * (2222953781448386821239 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082P03AtanMagnitude) = N3.frac (179167490337500000000) (2222953781448386821239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082P03AtanReduced = N3.frac (179167490337500000000) (2222953781448386821239) := rfl
  have hInt14 : (2222953781448386821239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2222953781448386821239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (179167490337500000000 : Int) * 2222953781448386821239 = (179167490337500000000 : Int) * 2222953781448386821239 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082P03AtanMagnitude) = q11EdgeS002G001082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082P03AtanIndex_exact : atIdx q11EdgeS002G001082P03AtanReduced = q11EdgeS002G001082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G001082P03AtanReduced = N3.frac (179167490337500000000) (2222953781448386821239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2222953781448386821239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2222953781448386821238 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (179167490337500000000 : Int) * 8 < (1 : Int) * 2222953781448386821239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789613858748386821238 rfl
  have hBridge13 : q11EdgeS002G001082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G001082P03AtanIndex]
theorem q11EdgeS002G001082P03AtanRatio_exact : (q11EdgeS002G001082P03AtanReduced - (q11EdgeS002G001082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082P03AtanReduced * ((q11EdgeS002G001082P03AtanIndex : Rat) / 4)) = q11EdgeS002G001082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G001082P03AtanReduced = N3.frac (179167490337500000000) (2222953781448386821239) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G001082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G001082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G001082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2222953781448386821239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2222953781448386821239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((179167490337500000000 : Int) * 1 - (0 : Int) * 2222953781448386821239) * (2222953781448386821239 : Int) = (179167490337500000000 : Int) * 2222953781448386821239 * 1 := rfl
  have hBridge16 : (q11EdgeS002G001082P03AtanReduced - ((q11EdgeS002G001082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (179167490337500000000) (2222953781448386821239) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2222953781448386821239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (179167490337500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2222953781448386821239 * 1 := rfl
  have hBridge22 : (q11EdgeS002G001082P03AtanReduced * ((q11EdgeS002G001082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082P03AtanReduced * ((q11EdgeS002G001082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2222953781448386821239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2222953781448386821239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (179167490337500000000 : Int) * 1 * (2222953781448386821239 : Int) = (179167490337500000000 : Int) * 2222953781448386821239 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P03AtanReduced - ((q11EdgeS002G001082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P03AtanReduced * ((q11EdgeS002G001082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (179167490337500000000) (2222953781448386821239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082P03AtanRatio = N3.frac (179167490337500000000) (2222953781448386821239) := rfl
  have hInt35 : (2222953781448386821239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2222953781448386821239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (179167490337500000000 : Int) * 2222953781448386821239 = (179167490337500000000 : Int) * 2222953781448386821239 := rfl
  have hBridge38 : ((q11EdgeS002G001082P03AtanReduced - ((q11EdgeS002G001082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P03AtanReduced * ((q11EdgeS002G001082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082P03AtanDown_exact : rdn q11EdgeS002G001082P03AtanRatio = q11EdgeS002G001082P03AtanDown := by
  have hBridge1 : q11EdgeS002G001082P03AtanRatio = N3.frac (179167490337500000000) (2222953781448386821239) := rfl
  have hInt2 : 0 < (2222953781448386821239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (88619358886 : Int) * 2222953781448386821239 ≤ (179167490337500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359976017268331820246 rfl
  have hInt4 : (179167490337500000000 : Int) * 1099511627776 < ((88619358886 : Int)+1) * 2222953781448386821239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1862977764180055000992 rfl
  have hBridge5 : (rdn q11EdgeS002G001082P03AtanRatio) = N3.frac (88619358886) 1099511627776 := root129_rdn_cert (88619358886 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P03AtanDown = N3.frac (44309679443) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88619358886 : Int) * 549755813888 = (44309679443 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082P03AtanRatio) = q11EdgeS002G001082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082P03AtanUp_exact : rup q11EdgeS002G001082P03AtanRatio = q11EdgeS002G001082P03AtanUp := by
  have hBridge1 : q11EdgeS002G001082P03AtanRatio = N3.frac (179167490337500000000) (2222953781448386821239) := rfl
  have hInt2 : 0 < (2222953781448386821239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((88619358887 : Int)-1) * 2222953781448386821239 < (179167490337500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359976017268331820245 rfl
  have hInt4 : (179167490337500000000 : Int) * 1099511627776 ≤ (88619358887 : Int) * 2222953781448386821239 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862977764180055000993 rfl
  have hBridge5 : (rup q11EdgeS002G001082P03AtanRatio) = N3.frac (88619358887) 1099511627776 := root129_rup_cert (88619358887 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P03AtanUp = N3.frac (88619358887) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88619358887 : Int) * 1099511627776 = (88619358887 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082P03AtanRatio) = q11EdgeS002G001082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082P03AtanH0 : Rat := ((8718941572795922895618714097340717541579278547713574749423193096323606537389779602366738916223592961556969178934229968877 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G001082P03AtanH1 : Rat := ((9599584113418131800038464270098872874203070671529125223596547808693277985548312831245873328749467 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G001082P03AtanH2 : Rat := ((19043313850626936574520237835527339572822994024198420175387043925075767837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G001082P03AtanH3 : Rat := ((8997593551162673707198888398288980265188516077615 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G001082P03AtanH4 : Rat := ((3306875874709157479329743 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G001082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P03AtanP1 : Rat := ((1963347692341416790249 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G001082P03AtanP2 : Rat := ((3854734161022366598407409935279929661482001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G001082P03AtanP3 : Rat := ((7568183419632890785880507500455765570113854373225365909905808249 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G001082P03AtanP4 : Rat := ((14858975452152808502893322810833006280236877546450406476661464677537297674295646964001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G001082P03AtanP5 : Rat := ((29173335164541976710736276018988528781453398354255762083726294722505496032337200174357442854014083070826249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G001082P03AtanP6 : Rat := ((57277400273206196664878023107361366253472477336499223332068312822982173634004013926688854603618964227843918634651655265956446001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G001082P03AtanH6_exact : hsum (-q11EdgeS002G001082P03AtanDown ^ 2) 6 0 = q11EdgeS002G001082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G001082P03AtanDown = N3.frac (44309679443) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44309679443 : Int) * (44309679443 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1963347692341416790249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P03AtanDown ^ 2) = (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) := pow_two q11EdgeS002G001082P03AtanDown
  have hBridge8 : (q11EdgeS002G001082P03AtanDown ^ 2) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P03AtanDown ^ 2)) = N3.frac (-1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082P03AtanH5_exact : hsum (-q11EdgeS002G001082P03AtanDown ^ 2) 5 1 = q11EdgeS002G001082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G001082P03AtanDown = N3.frac (44309679443) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44309679443 : Int) * (44309679443 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1963347692341416790249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P03AtanDown ^ 2) = (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) := pow_two q11EdgeS002G001082P03AtanDown
  have hBridge8 : (q11EdgeS002G001082P03AtanDown ^ 2) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P03AtanDown ^ 2)) = N3.frac (-1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1963347692341416790249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH6)) = q11EdgeS002G001082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P03AtanDown ^ 2) 5 0 q11EdgeS002G001082P03AtanH6 q11EdgeS002G001082P03AtanH5 q11EdgeS002G001082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b59658c0c302e46b : q11EdgeS002G001082P03AtanH4 = N3.frac (3306875874709157479329743) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P03AtanH4_exact : hsum (-q11EdgeS002G001082P03AtanDown ^ 2) 4 2 = q11EdgeS002G001082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G001082P03AtanDown = N3.frac (44309679443) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44309679443 : Int) * (44309679443 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1963347692341416790249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P03AtanDown ^ 2) = (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) := pow_two q11EdgeS002G001082P03AtanDown
  have hBridge8 : (q11EdgeS002G001082P03AtanDown ^ 2) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P03AtanDown ^ 2)) = N3.frac (-1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P03AtanH4 = N3.frac (3306875874709157479329743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b59658c0c302e46b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1963347692341416790249 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1963347692341416790249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH5) = N3.frac (-1963347692341416790249) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1963347692341416790249 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306875874709157479329743 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH5)) = N3.frac (3306875874709157479329743) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306875874709157479329743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306875874709157479329743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH5)) = q11EdgeS002G001082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P03AtanDown ^ 2) 4 1 q11EdgeS002G001082P03AtanH5 q11EdgeS002G001082P03AtanH4 q11EdgeS002G001082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cc809e34719fcc0e : q11EdgeS002G001082P03AtanH3 = N3.frac (8997593551162673707198888398288980265188516077615) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P03AtanH3_exact : hsum (-q11EdgeS002G001082P03AtanDown ^ 2) 3 3 = q11EdgeS002G001082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G001082P03AtanDown = N3.frac (44309679443) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44309679443 : Int) * (44309679443 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1963347692341416790249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P03AtanDown ^ 2) = (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) := pow_two q11EdgeS002G001082P03AtanDown
  have hBridge8 : (q11EdgeS002G001082P03AtanDown ^ 2) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P03AtanDown ^ 2)) = N3.frac (-1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P03AtanH3 = N3.frac (8997593551162673707198888398288980265188516077615) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cc809e34719fcc0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P03AtanH4 = N3.frac (3306875874709157479329743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b59658c0c302e46b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1963347692341416790249 : Int) * (3306875874709157479329743 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6492547117469728455201643449002988418938076007 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH4) = N3.frac (-6492547117469728455201643449002988418938076007) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6492547117469728455201643449002988418938076007 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8997593551162673707198888398288980265188516077615 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH4)) = N3.frac (8997593551162673707198888398288980265188516077615) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8997593551162673707198888398288980265188516077615 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8997593551162673707198888398288980265188516077615 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH4)) = q11EdgeS002G001082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P03AtanDown ^ 2) 3 2 q11EdgeS002G001082P03AtanH4 q11EdgeS002G001082P03AtanH3 q11EdgeS002G001082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_20676903e6c60f18 : q11EdgeS002G001082P03AtanH2 = N3.frac (19043313850626936574520237835527339572822994024198420175387043925075767837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P03AtanH2_exact : hsum (-q11EdgeS002G001082P03AtanDown ^ 2) 2 4 = q11EdgeS002G001082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G001082P03AtanDown = N3.frac (44309679443) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44309679443 : Int) * (44309679443 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1963347692341416790249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P03AtanDown ^ 2) = (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) := pow_two q11EdgeS002G001082P03AtanDown
  have hBridge8 : (q11EdgeS002G001082P03AtanDown ^ 2) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P03AtanDown ^ 2)) = N3.frac (-1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P03AtanH2 = N3.frac (19043313850626936574520237835527339572822994024198420175387043925075767837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_20676903e6c60f18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P03AtanH3 = N3.frac (8997593551162673707198888398288980265188516077615) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cc809e34719fcc0e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1963347692341416790249 : Int) * (8997593551162673707198888398288980265188516077615 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-17665404535301248849781082940914996274296009331578271104694644659176135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH3) = N3.frac (-17665404535301248849781082940914996274296009331578271104694644659176135) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-17665404535301248849781082940914996274296009331578271104694644659176135 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19043313850626936574520237835527339572822994024198420175387043925075767837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH3)) = N3.frac (19043313850626936574520237835527339572822994024198420175387043925075767837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19043313850626936574520237835527339572822994024198420175387043925075767837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19043313850626936574520237835527339572822994024198420175387043925075767837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH3)) = q11EdgeS002G001082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P03AtanDown ^ 2) 2 3 q11EdgeS002G001082P03AtanH3 q11EdgeS002G001082P03AtanH2 q11EdgeS002G001082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e39d633583dad740 : q11EdgeS002G001082P03AtanH1 = N3.frac (9599584113418131800038464270098872874203070671529125223596547808693277985548312831245873328749467) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P03AtanH1_exact : hsum (-q11EdgeS002G001082P03AtanDown ^ 2) 1 5 = q11EdgeS002G001082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G001082P03AtanDown = N3.frac (44309679443) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44309679443 : Int) * (44309679443 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1963347692341416790249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P03AtanDown ^ 2) = (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) := pow_two q11EdgeS002G001082P03AtanDown
  have hBridge8 : (q11EdgeS002G001082P03AtanDown ^ 2) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P03AtanDown ^ 2)) = N3.frac (-1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P03AtanH1 = N3.frac (9599584113418131800038464270098872874203070671529125223596547808693277985548312831245873328749467) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e39d633583dad740
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P03AtanH2 = N3.frac (19043313850626936574520237835527339572822994024198420175387043925075767837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_20676903e6c60f18
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1963347692341416790249 : Int) * (19043313850626936574520237835527339572822994024198420175387043925075767837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-37388646303161735767200068283286080352100122697179265812956320348377417876061525303037649421413 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH2) = N3.frac (-37388646303161735767200068283286080352100122697179265812956320348377417876061525303037649421413) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-37388646303161735767200068283286080352100122697179265812956320348377417876061525303037649421413 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9599584113418131800038464270098872874203070671529125223596547808693277985548312831245873328749467 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH2)) = N3.frac (9599584113418131800038464270098872874203070671529125223596547808693277985548312831245873328749467) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9599584113418131800038464270098872874203070671529125223596547808693277985548312831245873328749467 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9599584113418131800038464270098872874203070671529125223596547808693277985548312831245873328749467 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH2)) = q11EdgeS002G001082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P03AtanDown ^ 2) 1 4 q11EdgeS002G001082P03AtanH2 q11EdgeS002G001082P03AtanH1 q11EdgeS002G001082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bf2c1a69b9eab29c : q11EdgeS002G001082P03AtanH0 = N3.frac (8718941572795922895618714097340717541579278547713574749423193096323606537389779602366738916223592961556969178934229968877) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P03AtanH0_exact : hsum (-q11EdgeS002G001082P03AtanDown ^ 2) 0 6 = q11EdgeS002G001082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G001082P03AtanDown = N3.frac (44309679443) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44309679443 : Int) * (44309679443 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1963347692341416790249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P03AtanDown ^ 2) = (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) := pow_two q11EdgeS002G001082P03AtanDown
  have hBridge8 : (q11EdgeS002G001082P03AtanDown ^ 2) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P03AtanDown ^ 2)) = N3.frac (-1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P03AtanH0 = N3.frac (8718941572795922895618714097340717541579278547713574749423193096323606537389779602366738916223592961556969178934229968877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bf2c1a69b9eab29c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P03AtanH1 = N3.frac (9599584113418131800038464270098872874203070671529125223596547808693277985548312831245873328749467) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e39d633583dad740
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1963347692341416790249 : Int) * (9599584113418131800038464270098872874203070671529125223596547808693277985548312831245873328749467 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-18847321316516814496285835267130255835204432904842703661020449001924722657441822820488768459685930948308644196209547283 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH1) = N3.frac (-18847321316516814496285835267130255835204432904842703661020449001924722657441822820488768459685930948308644196209547283) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-18847321316516814496285835267130255835204432904842703661020449001924722657441822820488768459685930948308644196209547283 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8718941572795922895618714097340717541579278547713574749423193096323606537389779602366738916223592961556969178934229968877 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH1)) = N3.frac (8718941572795922895618714097340717541579278547713574749423193096323606537389779602366738916223592961556969178934229968877) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8718941572795922895618714097340717541579278547713574749423193096323606537389779602366738916223592961556969178934229968877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8718941572795922895618714097340717541579278547713574749423193096323606537389779602366738916223592961556969178934229968877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P03AtanDown ^ 2)) * q11EdgeS002G001082P03AtanH1)) = q11EdgeS002G001082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P03AtanDown ^ 2) 0 5 q11EdgeS002G001082P03AtanH1 q11EdgeS002G001082P03AtanH0 q11EdgeS002G001082P03AtanH1_exact hBridge33
theorem q11EdgeS002G001082P03AtanP0_exact : (q11EdgeS002G001082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G001082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c4027a8b0ac71328 : q11EdgeS002G001082P03AtanP1 = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P03AtanP1_exact : (q11EdgeS002G001082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G001082P03AtanP1 = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c4027a8b0ac71328
  have hBridge2 : q11EdgeS002G001082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P03AtanDown = N3.frac (44309679443) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44309679443 : Int) * (44309679443 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1963347692341416790249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P03AtanDown ^ 2) = (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) := pow_two q11EdgeS002G001082P03AtanDown
  have hBridge10 : (q11EdgeS002G001082P03AtanDown ^ 2) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1963347692341416790249 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1963347692341416790249 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P03AtanP0 * (q11EdgeS002G001082P03AtanDown ^ 2)) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1963347692341416790249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1963347692341416790249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P03AtanP0 * (q11EdgeS002G001082P03AtanDown ^ 2)) = q11EdgeS002G001082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P03AtanDown ^ 2) 0 q11EdgeS002G001082P03AtanP0 q11EdgeS002G001082P03AtanP1 q11EdgeS002G001082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cc70dfa1b71e9da6 : q11EdgeS002G001082P03AtanP2 = N3.frac (3854734161022366598407409935279929661482001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P03AtanP2_exact : (q11EdgeS002G001082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G001082P03AtanP2 = N3.frac (3854734161022366598407409935279929661482001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cc70dfa1b71e9da6
  have hBridge2 : q11EdgeS002G001082P03AtanP1 = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c4027a8b0ac71328
  have hBridge3 : q11EdgeS002G001082P03AtanDown = N3.frac (44309679443) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44309679443 : Int) * (44309679443 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1963347692341416790249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P03AtanDown ^ 2) = (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) := pow_two q11EdgeS002G001082P03AtanDown
  have hBridge10 : (q11EdgeS002G001082P03AtanDown ^ 2) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1963347692341416790249 : Int) * (1963347692341416790249 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3854734161022366598407409935279929661482001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P03AtanP1 * (q11EdgeS002G001082P03AtanDown ^ 2)) = N3.frac (3854734161022366598407409935279929661482001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3854734161022366598407409935279929661482001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3854734161022366598407409935279929661482001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P03AtanP1 * (q11EdgeS002G001082P03AtanDown ^ 2)) = q11EdgeS002G001082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P03AtanDown ^ 2) 1 q11EdgeS002G001082P03AtanP1 q11EdgeS002G001082P03AtanP2 q11EdgeS002G001082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bf0eb6df88b9aa54 : q11EdgeS002G001082P03AtanP3 = N3.frac (7568183419632890785880507500455765570113854373225365909905808249) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P03AtanP3_exact : (q11EdgeS002G001082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G001082P03AtanP3 = N3.frac (7568183419632890785880507500455765570113854373225365909905808249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bf0eb6df88b9aa54
  have hBridge2 : q11EdgeS002G001082P03AtanP2 = N3.frac (3854734161022366598407409935279929661482001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cc70dfa1b71e9da6
  have hBridge3 : q11EdgeS002G001082P03AtanDown = N3.frac (44309679443) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44309679443 : Int) * (44309679443 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1963347692341416790249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P03AtanDown ^ 2) = (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) := pow_two q11EdgeS002G001082P03AtanDown
  have hBridge10 : (q11EdgeS002G001082P03AtanDown ^ 2) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3854734161022366598407409935279929661482001 : Int) * (1963347692341416790249 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7568183419632890785880507500455765570113854373225365909905808249 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P03AtanP2 * (q11EdgeS002G001082P03AtanDown ^ 2)) = N3.frac (7568183419632890785880507500455765570113854373225365909905808249) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7568183419632890785880507500455765570113854373225365909905808249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7568183419632890785880507500455765570113854373225365909905808249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P03AtanP2 * (q11EdgeS002G001082P03AtanDown ^ 2)) = q11EdgeS002G001082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P03AtanDown ^ 2) 2 q11EdgeS002G001082P03AtanP2 q11EdgeS002G001082P03AtanP3 q11EdgeS002G001082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ac8cfb5e51d49b61 : q11EdgeS002G001082P03AtanP4 = N3.frac (14858975452152808502893322810833006280236877546450406476661464677537297674295646964001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P03AtanP4_exact : (q11EdgeS002G001082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G001082P03AtanP4 = N3.frac (14858975452152808502893322810833006280236877546450406476661464677537297674295646964001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac8cfb5e51d49b61
  have hBridge2 : q11EdgeS002G001082P03AtanP3 = N3.frac (7568183419632890785880507500455765570113854373225365909905808249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bf0eb6df88b9aa54
  have hBridge3 : q11EdgeS002G001082P03AtanDown = N3.frac (44309679443) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44309679443 : Int) * (44309679443 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1963347692341416790249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P03AtanDown ^ 2) = (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) := pow_two q11EdgeS002G001082P03AtanDown
  have hBridge10 : (q11EdgeS002G001082P03AtanDown ^ 2) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7568183419632890785880507500455765570113854373225365909905808249 : Int) * (1963347692341416790249 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (14858975452152808502893322810833006280236877546450406476661464677537297674295646964001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P03AtanP3 * (q11EdgeS002G001082P03AtanDown ^ 2)) = N3.frac (14858975452152808502893322810833006280236877546450406476661464677537297674295646964001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14858975452152808502893322810833006280236877546450406476661464677537297674295646964001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (14858975452152808502893322810833006280236877546450406476661464677537297674295646964001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P03AtanP3 * (q11EdgeS002G001082P03AtanDown ^ 2)) = q11EdgeS002G001082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P03AtanDown ^ 2) 3 q11EdgeS002G001082P03AtanP3 q11EdgeS002G001082P03AtanP4 q11EdgeS002G001082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9cc5002e7a222afc : q11EdgeS002G001082P03AtanP5 = N3.frac (29173335164541976710736276018988528781453398354255762083726294722505496032337200174357442854014083070826249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P03AtanP5_exact : (q11EdgeS002G001082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G001082P03AtanP5 = N3.frac (29173335164541976710736276018988528781453398354255762083726294722505496032337200174357442854014083070826249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9cc5002e7a222afc
  have hBridge2 : q11EdgeS002G001082P03AtanP4 = N3.frac (14858975452152808502893322810833006280236877546450406476661464677537297674295646964001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac8cfb5e51d49b61
  have hBridge3 : q11EdgeS002G001082P03AtanDown = N3.frac (44309679443) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44309679443 : Int) * (44309679443 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1963347692341416790249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P03AtanDown ^ 2) = (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) := pow_two q11EdgeS002G001082P03AtanDown
  have hBridge10 : (q11EdgeS002G001082P03AtanDown ^ 2) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14858975452152808502893322810833006280236877546450406476661464677537297674295646964001 : Int) * (1963347692341416790249 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (29173335164541976710736276018988528781453398354255762083726294722505496032337200174357442854014083070826249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P03AtanP4 * (q11EdgeS002G001082P03AtanDown ^ 2)) = N3.frac (29173335164541976710736276018988528781453398354255762083726294722505496032337200174357442854014083070826249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29173335164541976710736276018988528781453398354255762083726294722505496032337200174357442854014083070826249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (29173335164541976710736276018988528781453398354255762083726294722505496032337200174357442854014083070826249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P03AtanP4 * (q11EdgeS002G001082P03AtanDown ^ 2)) = q11EdgeS002G001082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P03AtanDown ^ 2) 4 q11EdgeS002G001082P03AtanP4 q11EdgeS002G001082P03AtanP5 q11EdgeS002G001082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0698e4f5640e9020 : q11EdgeS002G001082P03AtanP6 = N3.frac (57277400273206196664878023107361366253472477336499223332068312822982173634004013926688854603618964227843918634651655265956446001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P03AtanP6_exact : (q11EdgeS002G001082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G001082P03AtanP6 = N3.frac (57277400273206196664878023107361366253472477336499223332068312822982173634004013926688854603618964227843918634651655265956446001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0698e4f5640e9020
  have hBridge2 : q11EdgeS002G001082P03AtanP5 = N3.frac (29173335164541976710736276018988528781453398354255762083726294722505496032337200174357442854014083070826249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9cc5002e7a222afc
  have hBridge3 : q11EdgeS002G001082P03AtanDown = N3.frac (44309679443) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44309679443 : Int) * (44309679443 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1963347692341416790249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P03AtanDown ^ 2) = (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanDown) := pow_two q11EdgeS002G001082P03AtanDown
  have hBridge10 : (q11EdgeS002G001082P03AtanDown ^ 2) = N3.frac (1963347692341416790249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29173335164541976710736276018988528781453398354255762083726294722505496032337200174357442854014083070826249 : Int) * (1963347692341416790249 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (57277400273206196664878023107361366253472477336499223332068312822982173634004013926688854603618964227843918634651655265956446001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P03AtanP5 * (q11EdgeS002G001082P03AtanDown ^ 2)) = N3.frac (57277400273206196664878023107361366253472477336499223332068312822982173634004013926688854603618964227843918634651655265956446001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57277400273206196664878023107361366253472477336499223332068312822982173634004013926688854603618964227843918634651655265956446001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (57277400273206196664878023107361366253472477336499223332068312822982173634004013926688854603618964227843918634651655265956446001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P03AtanP5 * (q11EdgeS002G001082P03AtanDown ^ 2)) = q11EdgeS002G001082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P03AtanDown ^ 2) 5 q11EdgeS002G001082P03AtanP5 q11EdgeS002G001082P03AtanP6 q11EdgeS002G001082P03AtanP5_exact hBridge19
def q11EdgeS002G001082P03AtanSeries : QI := ⟨((1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797 : Rat) / (45045 * 2 ^ 507)), ((1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G001082P03AtanShifted : QI := ⟨((1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797 : Rat) / (45045 * 2 ^ 507)), ((1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G001082P03AtanPositive : QI := ⟨((536511414012524729466585397153716555558430223135224886725698131269126091139060140974263479549223520757928708045570950483561294875463724606263613630325957965024198479788721 : Rat) / (859165191650390625 * 2 ^ 507)), ((536511414012852469435205026455962344768415063648026025039270090087442820732790688695354169652668792129115311174369978508046953493145284319523970769831731176870660681024847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G001082P03AtanValue : QI := ⟨((819340309171 : Rat) / 549755813888), ((204835077293 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_388ef648b0cd7cc4 : q11EdgeS002G001082P03AtanSeries.lo = N3.frac (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3e28762a2c44c4e : q11EdgeS002G001082P03AtanSeries.hi = N3.frac (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P03AtanSeries_exact : atser q11EdgeS002G001082P03AtanRatio = q11EdgeS002G001082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082P03AtanRatio q11EdgeS002G001082P03AtanDown q11EdgeS002G001082P03AtanUp q11EdgeS002G001082P03AtanH0 q11EdgeS002G001082P03AtanP6 q11EdgeS002G001082P03AtanSeries
    q11EdgeS002G001082P03AtanDown_exact q11EdgeS002G001082P03AtanUp_exact q11EdgeS002G001082P03AtanH0_exact q11EdgeS002G001082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P03AtanDown = N3.frac (44309679443) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G001082P03AtanUp = N3.frac (88619358887) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082P03AtanH0 = N3.frac (8718941572795922895618714097340717541579278547713574749423193096323606537389779602366738916223592961556969178934229968877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bf2c1a69b9eab29c
  have hBridge7 : q11EdgeS002G001082P03AtanP6 = N3.frac (57277400273206196664878023107361366253472477336499223332068312822982173634004013926688854603618964227843918634651655265956446001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0698e4f5640e9020
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (44309679443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44309679443 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (44309679443 : Int) * (8718941572795922895618714097340717541579278547713574749423193096323606537389779602366738916223592961556969178934229968877 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (386333506172833592762209570805032293018984856420395077726560735247589627465400328125290205503140636240300326501206638300983736695511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanH0) = N3.frac (386333506172833592762209570805032293018984856420395077726560735247589627465400328125290205503140636240300326501206638300983736695511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44309679443 : Int) * (57277400273206196664878023107361366253472477336499223332068312822982173634004013926688854603618964227843918634651655265956446001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2537943245434167196061960900582728912253883356403363029662413283364186517026084261666890849887191132651448049738389076803873033103849257443 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanP6) = N3.frac (2537943245434167196061960900582728912253883356403363029662413283364186517026084261666890849887191132651448049738389076803873033103849257443) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2537943245434167196061960900582728912253883356403363029662413283364186517026084261666890849887191132651448049738389076803873033103849257443 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2537943245434167196061960900582728912253883356403363029662413283364186517026084261666890849887191132651448049738389076803873033103849257443 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanP6) / (13 : Rat)) = N3.frac (2537943245434167196061960900582728912253883356403363029662413283364186517026084261666890849887191132651448049738389076803873033103849257443) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((386333506172833592762209570805032293018984856420395077726560735247589627465400328125290205503140636240300326501206638300983736695511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2537943245434167196061960900582728912253883356403363029662413283364186517026084261666890849887191132651448049738389076803873033103849257443 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanH0) - ((q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanP6) / (13 : Rat))) = N3.frac (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((386333506172833592762209570805032293018984856420395077726560735247589627465400328125290205503140636240300326501206638300983736695511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2537943245434167196061960900582728912253883356403363029662413283364186517026084261666890849887191132651448049738389076803873033103849257443 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1517907789432414108881981334548936447606671594286504542368560684487189664448191279873163735923738674485394045850637531943057449562720454204864401556137361787 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanH0) + ((q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanP6) / (13 : Rat))) = N3.frac (1517907789432414108881981334548936447606671594286504542368560684487189664448191279873163735923738674485394045850637531943057449562720454204864401556137361787) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((88619358887 : Int) * 549755813888 - (44309679443 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G001082P03AtanUp - q11EdgeS002G001082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1517907789432414108881981334548936447606671594286504542368560684487189664448191279873163735923738674485394045850637531943057449562720454204864401556137361787 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanH0) + ((q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P03AtanUp - q11EdgeS002G001082P03AtanDown)) = N3.frac (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082P03AtanSeries.lo = N3.frac (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_388ef648b0cd7cc4
  have hBridge52 : q11EdgeS002G001082P03AtanSeries.hi = N3.frac (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3e28762a2c44c4e
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanH0) - ((q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanP6) / (13 : Rat))) = q11EdgeS002G001082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanH0) + ((q11EdgeS002G001082P03AtanDown * q11EdgeS002G001082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P03AtanUp - q11EdgeS002G001082P03AtanDown)) = q11EdgeS002G001082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2fa75cc666cf2825 : q11EdgeS002G001082P03AtanShifted.lo = N3.frac (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_303cd11ed29eeba8 : q11EdgeS002G001082P03AtanShifted.hi = N3.frac (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P03AtanShifted_exact : atanS q11EdgeS002G001082P03AtanReduced = q11EdgeS002G001082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082P03AtanReduced q11EdgeS002G001082P03AtanRatio q11EdgeS002G001082P03AtanIndex q11EdgeS002G001082P03AtanSeries q11EdgeS002G001082P03AtanShifted
    q11EdgeS002G001082P03AtanIndex_exact q11EdgeS002G001082P03AtanRatio_exact q11EdgeS002G001082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P03AtanSeries.lo = N3.frac (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_388ef648b0cd7cc4
  have hBridge5 : q11EdgeS002G001082P03AtanSeries.hi = N3.frac (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3e28762a2c44c4e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G001082P03AtanSeries.lo) = N3.frac (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G001082P03AtanSeries.hi) = N3.frac (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G001082P03AtanShifted.lo = N3.frac (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2fa75cc666cf2825
  have hBridge17 : q11EdgeS002G001082P03AtanShifted.hi = N3.frac (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_303cd11ed29eeba8
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G001082P03AtanSeries.lo) = q11EdgeS002G001082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G001082P03AtanSeries.hi) = q11EdgeS002G001082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G001082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ceb3435016088ae4 : q11EdgeS002G001082P03AtanPositive.lo = N3.frac (536511414012524729466585397153716555558430223135224886725698131269126091139060140974263479549223520757928708045570950483561294875463724606263613630325957965024198479788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d534fb2398746d9 : q11EdgeS002G001082P03AtanPositive.hi = N3.frac (536511414012852469435205026455962344768415063648026025039270090087442820732790688695354169652668792129115311174369978508046953493145284319523970769831731176870660681024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P03AtanPositive_exact : atanP q11EdgeS002G001082P03AtanMagnitude = q11EdgeS002G001082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082P03AtanMagnitude q11EdgeS002G001082P03AtanReduced q11EdgeS002G001082P03AtanShifted q11EdgeS002G001082P03AtanPositive
    q11EdgeS002G001082P03AtanReduced_exact q11EdgeS002G001082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P03AtanMagnitude = N3.frac (2222953781448386821239) (179167490337500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (179167490337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179167490337499999999 rfl
  have hInt7 : (1 : Int) * 179167490337500000000 < (2222953781448386821239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2043786291110886821238 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082P03AtanShifted.lo = N3.frac (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2fa75cc666cf2825
  have hBridge24 : q11EdgeS002G001082P03AtanShifted.hi = N3.frac (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_303cd11ed29eeba8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1517907789449579534107687373374935476807847519120787452932079193458191950244861796227550496465525684789653688897621712132554979021744557484219081830993543547 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (536511414012524729466585397153716555558430223135224886725698131269126091139060140974263479549223520757928708045570950483561294875463724606263613630325957965024198479788721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P03AtanShifted.hi) = N3.frac (536511414012524729466585397153716555558430223135224886725698131269126091139060140974263479549223520757928708045570950483561294875463724606263613630325957965024198479788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1517907789432396520935290475770267738217630555975142622956900809181394103924137566060600745159805322931804327616088257408072762526418203364744991880783281797 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (536511414012852469435205026455962344768415063648026025039270090087442820732790688695354169652668792129115311174369978508046953493145284319523970769831731176870660681024847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P03AtanShifted.lo) = N3.frac (536511414012852469435205026455962344768415063648026025039270090087442820732790688695354169652668792129115311174369978508046953493145284319523970769831731176870660681024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082P03AtanPositive.lo = N3.frac (536511414012524729466585397153716555558430223135224886725698131269126091139060140974263479549223520757928708045570950483561294875463724606263613630325957965024198479788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ceb3435016088ae4
  have hBridge46 : q11EdgeS002G001082P03AtanPositive.hi = N3.frac (536511414012852469435205026455962344768415063648026025039270090087442820732790688695354169652668792129115311174369978508046953493145284319523970769831731176870660681024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d534fb2398746d9
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (536511414012524729466585397153716555558430223135224886725698131269126091139060140974263479549223520757928708045570950483561294875463724606263613630325957965024198479788721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (536511414012524729466585397153716555558430223135224886725698131269126091139060140974263479549223520757928708045570950483561294875463724606263613630325957965024198479788721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P03AtanShifted.hi) = q11EdgeS002G001082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (536511414012852469435205026455962344768415063648026025039270090087442820732790688695354169652668792129115311174369978508046953493145284319523970769831731176870660681024847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (536511414012852469435205026455962344768415063648026025039270090087442820732790688695354169652668792129115311174369978508046953493145284319523970769831731176870660681024847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P03AtanShifted.lo) = q11EdgeS002G001082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082P03AtanValue_exact : atanI q11EdgeS002G001082P03AtanArgument = q11EdgeS002G001082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082P03AtanArgument q11EdgeS002G001082P03AtanMagnitude q11EdgeS002G001082P03AtanPositive q11EdgeS002G001082P03AtanValue
    q11EdgeS002G001082P03AtanMagnitude_exact q11EdgeS002G001082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P03AtanArgument = N3.frac (2222953781448386821239) (179167490337500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (179167490337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179167490337499999999 rfl
  have hInt7 : (0 : Int) * 179167490337500000000 ≤ (2222953781448386821239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2222953781448386821239 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P03AtanPositive.lo = N3.frac (536511414012524729466585397153716555558430223135224886725698131269126091139060140974263479549223520757928708045570950483561294875463724606263613630325957965024198479788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ceb3435016088ae4
  have hBridge10 : q11EdgeS002G001082P03AtanPositive.hi = N3.frac (536511414012852469435205026455962344768415063648026025039270090087442820732790688695354169652668792129115311174369978508046953493145284319523970769831731176870660681024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d534fb2398746d9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1638680618342 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (536511414012524729466585397153716555558430223135224886725698131269126091139060140974263479549223520757928708045570950483561294875463724606263613630325957965024198479788721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 346447818966455875390054902695570342089003492187986416617383424995066123966535781163733097959764465536140638002822052770534425442864169299565462928190545742201263275114496 rfl
  have hInt13 : (536511414012524729466585397153716555558430223135224886725698131269126091139060140974263479549223520757928708045570950483561294875463724606263613630325957965024198479788721 : Int) * 1099511627776 < ((1638680618342 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13537239462942831970160258177474589091657252353053264638170431635525543169813255273564024376222723816549036524829176229978736962188095178186449975284654257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G001082P03AtanPositive.lo) = N3.frac (1638680618342) 1099511627776 := root129_rdn_cert (1638680618342 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1638680618344 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (536511414012852469435205026455962344768415063648026025039270090087442820732790688695354169652668792129115311174369978508046953493145284319523970769831731176870660681024847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 346816666921280941927814528534734475422072900188170688598094368299980145982658666484720126687210786973364850644038915664515038583250995370909370331514687210190240871350271 rfl
  have hInt17 : (536511414012852469435205026455962344768415063648026025039270090087442820732790688695354169652668792129115311174369978508046953493145284319523970769831731176870660681024847 : Int) * 1099511627776 ≤ (1638680618344 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13168391508117765432400632338310455758587844352868992657459488330611521153690369952576995648776402379324823883612313335998123821801269106842542571960512789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G001082P03AtanPositive.hi) = N3.frac (1638680618344) 1099511627776 := root129_rup_cert (1638680618344 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082P03AtanValue.lo = N3.frac (819340309171) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G001082P03AtanValue.hi = N3.frac (204835077293) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1638680618342 : Int) * 549755813888 = (819340309171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082P03AtanPositive.lo) = q11EdgeS002G001082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1638680618344 : Int) * 137438953472 = (204835077293 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082P03AtanPositive.hi) = q11EdgeS002G001082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082P03 : EV := ⟨⟨((-593769980773 : Rat) / 1099511627776), ((-593769980767 : Rat) / 1099511627776)⟩, ⟨((39515132745 : Rat) / 68719476736), ((632242123923 : Rat) / 1099511627776)⟩, ⟨((819340309171 : Rat) / 549755813888), ((204835077293 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G001082P03AtU_exact : edge q11EdgeS002G001082P03U q11EdgeS002G001082Y = q11EdgeS002G001082P03 := by
  refine q11Edge082_exact q11EdgeS002G001082P03U q11EdgeS002G001082Y q11EdgeS002G001082P03LogArgument q11EdgeS002G001082P03AtanArgument q11EdgeS002G001082P03LogValue q11EdgeS002G001082P03AtanValue q11EdgeS002G001082P03
    q11EdgeS002G001082P03LogArgument_exact q11EdgeS002G001082P03AtanArgument_exact q11EdgeS002G001082P03LogValue_exact q11EdgeS002G001082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P03U = N3.frac (2222953781448386821239) (1254897082754918961250) := rfl
  have hBridge5 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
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
  have hInt17 : 0 < (1254897082754918961250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254897082754918961249 rfl
  have hInt18 : (0 : Int) * 1254897082754918961250 ≤ (2222953781448386821239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2222953781448386821239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082P03LogValue.lo = N3.frac (39515132745) (34359738368) := rfl
  have hBridge25 : q11EdgeS002G001082P03LogValue.hi = N3.frac (632242123923) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (39515132745 : Int) * (68719476736 : Int) = (39515132745 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P03LogValue.lo) = N3.frac (39515132745) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (632242123923 : Int) * (1099511627776 : Int) = (632242123923 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P03LogValue.hi) = N3.frac (632242123923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082P03AtanValue.lo = N3.frac (819340309171) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G001082P03AtanValue.hi = N3.frac (204835077293) (137438953472) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39515132745 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-29204343991 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P03LogValue.lo) - (1 : Rat)) = N3.frac (-29204343991) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1254897082754918961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86235870884450920347184660480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2222953781448386821239 : Int) * (-29204343991 : Int) * (86235870884450920347184660480000 : Int) = (-64919906909512922939494780824849 : Int) * 1254897082754918961250 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS002G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P03LogValue.lo) - (1 : Rat))) = N3.frac (-64919906909512922939494780824849) (86235870884450920347184660480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (819340309171 : Int) * (4311793544222546017359233024 : Int) = (917494668290746282095078125 : Int) * 1003917666203935169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082P03AtanValue.lo) = N3.frac (917494668290746282095078125) (4311793544222546017359233024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86235870884450920347184660480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86235870884450920347184660480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-64919906909512922939494780824849 : Int) * 4311793544222546017359233024 + (917494668290746282095078125 : Int) * 86235870884450920347184660480000) * (86235870884450920347184660480000 : Int) = (-46570013543697997297593218324849 : Int) * 86235870884450920347184660480000 * 4311793544222546017359233024 := rfl
  have hBridge57 : ((q11EdgeS002G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P03AtanValue.lo)) = N3.frac (-46570013543697997297593218324849) (86235870884450920347184660480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((632242123923 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-467269503853 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P03LogValue.hi) - (1 : Rat)) = N3.frac (-467269503853) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1254897082754918961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1379773934151214725554954567680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2222953781448386821239 : Int) * (-467269503853 : Int) * (1379773934151214725554954567680000 : Int) = (-1038718510545537905687571332733867 : Int) * 1254897082754918961250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1038718510545537905687571332733867) (1379773934151214725554954567680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077948386055636504339808256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (204835077293 : Int) * (1077948386055636504339808256 : Int) = (229373667072966519727421875 : Int) * 1003917666203935169 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082P03AtanValue.hi) = N3.frac (229373667072966519727421875) (1077948386055636504339808256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1379773934151214725554954567680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077948386055636504339808256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1379773934151214725554954567680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1038718510545537905687571332733867 : Int) * 1077948386055636504339808256 + (229373667072966519727421875 : Int) * 1379773934151214725554954567680000) * (1379773934151214725554954567680000 : Int) = (-745120216692140760436471332733867 : Int) * 1379773934151214725554954567680000 * 1077948386055636504339808256 := rfl
  have hBridge77 : ((q11EdgeS002G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P03AtanValue.hi)) = N3.frac (-745120216692140760436471332733867) (1379773934151214725554954567680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86235870884450920347184660480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-593769980773 : Int) * 86235870884450920347184660480000 ≤ (-46570013543697997297593218324849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21582363982021770436857011634176 rfl
  have hInt80 : (-46570013543697997297593218324849 : Int) * 1099511627776 < ((-593769980773 : Int)+1) * 86235870884450920347184660480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64653506902429149910327648845823 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P03AtanValue.lo))) = N3.frac (-593769980773) 1099511627776 := root129_rdn_cert (-593769980773 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1379773934151214725554954567680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-593769980767 : Int)-1) * 1379773934151214725554954567680000 < (-745120216692140760436471332733867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1172932222980716486693137005150207 rfl
  have hInt84 : (-745120216692140760436471332733867 : Int) * 1099511627776 ≤ (-593769980767 : Int) * 1379773934151214725554954567680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206841711170498238861817562529792 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P03AtanValue.hi))) = N3.frac (-593769980767) 1099511627776 := root129_rup_cert (-593769980767 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082P03.g.lo = N3.frac (-593769980773) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-593769980773 : Int) * 1099511627776 = (-593769980773 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P03AtanValue.lo))) = q11EdgeS002G001082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082P03.g.hi = N3.frac (-593769980767) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-593769980767 : Int) * 1099511627776 = (-593769980767 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P03AtanValue.hi))) = q11EdgeS002G001082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082P03.l.lo = N3.frac (39515132745) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39515132745 : Int) * 68719476736 = (39515132745 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P03LogValue.lo) = q11EdgeS002G001082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082P03.l.hi = N3.frac (632242123923) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (632242123923 : Int) * 1099511627776 = (632242123923 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P03LogValue.hi) = q11EdgeS002G001082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082P03.a.lo = N3.frac (819340309171) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (819340309171 : Int) * 549755813888 = (819340309171 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G001082P03AtanValue.lo = q11EdgeS002G001082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082P03.a.hi = N3.frac (204835077293) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (204835077293 : Int) * 137438953472 = (204835077293 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G001082P03AtanValue.hi = q11EdgeS002G001082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082P03_exact : edge (q11EdgeS002G001082X - pinnedEdge 3) q11EdgeS002G001082Y = q11EdgeS002G001082P03 := by
  rw [q11EdgeS002G001082P03U_exact]
  exact q11EdgeS002G001082P03AtU_exact

end Li2Lean.P0.Q11Data
end
