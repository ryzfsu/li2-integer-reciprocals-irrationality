/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G002.Coordinates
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
def q11EdgeS001G002082P03U : Rat := ((556429909874110361271 : Rat) / 312832288604088801250)
def q11EdgeS001G002082P03LogArgument : Rat := ((310158792936479980143504794859318136735441 : Rat) / 97864040793271908065352799795662001562500)
def q11EdgeS001G002082P03AtanArgument : Rat := ((556429909874110361271 : Rat) / 23335559431250000000)
theorem q11EdgeS001G002082P03U_exact : q11EdgeS001G002082X - pinnedEdge 3 = q11EdgeS001G002082P03U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312832288604088801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007800361006663448209 : Int) * 32 - (20 : Int) * 1251329154416355205000) * (312832288604088801250 : Int) = (556429909874110361271 : Int) * 1251329154416355205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G002082X - pinnedEdge 3) = N3.frac (556429909874110361271) (312832288604088801250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G002082P03U = N3.frac (556429909874110361271) (312832288604088801250) := rfl
  have hInt9 : (312832288604088801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312832288604088801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (556429909874110361271 : Int) * 312832288604088801250 = (556429909874110361271 : Int) * 312832288604088801250 := rfl
  have hBridge12 : (q11EdgeS001G002082X - pinnedEdge 3) = q11EdgeS001G002082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G002082P03LogArgument_exact : q11EdgeS001G002082P03U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082P03LogArgument := by
  have hBridge1 : q11EdgeS001G002082P03U = N3.frac (556429909874110361271) (312832288604088801250) := rfl
  have hInt2 : (312832288604088801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312832288604088801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97864040793271908065352799795662001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556429909874110361271 : Int) * (556429909874110361271 : Int) * (97864040793271908065352799795662001562500 : Int) = (309614244602510579320028232359318136735441 : Int) * 312832288604088801250 * 312832288604088801250 := rfl
  have hBridge6 : (q11EdgeS001G002082P03U * q11EdgeS001G002082P03U) = N3.frac (309614244602510579320028232359318136735441) (97864040793271908065352799795662001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P03U ^ 2) = (q11EdgeS001G002082P03U * q11EdgeS001G002082P03U) := pow_two q11EdgeS001G002082P03U
  have hBridge8 : (q11EdgeS001G002082P03U ^ 2) = N3.frac (309614244602510579320028232359318136735441) (97864040793271908065352799795662001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt10 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62632986107694021161825791869223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18668447545000000 : Int) * (18668447545000000 : Int) * (62632986107694021161825791869223681 : Int) = (348510933740416527025000000000000 : Int) * 250265830883271041 * 250265830883271041 := rfl
  have hBridge14 : (q11EdgeS001G002082Y * q11EdgeS001G002082Y) = N3.frac (348510933740416527025000000000000) (62632986107694021161825791869223681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G002082Y ^ 2) = (q11EdgeS001G002082Y * q11EdgeS001G002082Y) := pow_two q11EdgeS001G002082Y
  have hBridge16 : (q11EdgeS001G002082Y ^ 2) = N3.frac (348510933740416527025000000000000) (62632986107694021161825791869223681) := hBridge15.trans hBridge14
  have hInt17 : (97864040793271908065352799795662001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62632986107694021161825791869223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97864040793271908065352799795662001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309614244602510579320028232359318136735441 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 97864040793271908065352799795662001562500) * (97864040793271908065352799795662001562500 : Int) = (310158792936479980143504794859318136735441 : Int) * 97864040793271908065352799795662001562500 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082P03U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (310158792936479980143504794859318136735441) (97864040793271908065352799795662001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082P03LogArgument = N3.frac (310158792936479980143504794859318136735441) (97864040793271908065352799795662001562500) := rfl
  have hInt23 : (97864040793271908065352799795662001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97864040793271908065352799795662001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310158792936479980143504794859318136735441 : Int) * 97864040793271908065352799795662001562500 = (310158792936479980143504794859318136735441 : Int) * 97864040793271908065352799795662001562500 := rfl
  have hBridge26 : ((q11EdgeS001G002082P03U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082P03AtanArgument_exact : q11EdgeS001G002082P03U / q11EdgeS001G002082Y = q11EdgeS001G002082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G002082P03U = N3.frac (556429909874110361271) (312832288604088801250) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (312832288604088801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23335559431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (556429909874110361271 : Int) * 250265830883271041 * (23335559431250000000 : Int) = (556429909874110361271 : Int) * 312832288604088801250 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082P03U / q11EdgeS001G002082Y) = N3.frac (556429909874110361271) (23335559431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082P03AtanArgument = N3.frac (556429909874110361271) (23335559431250000000) := rfl
  have hInt10 : (23335559431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23335559431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (556429909874110361271 : Int) * 23335559431250000000 = (556429909874110361271 : Int) * 23335559431250000000 := rfl
  have hBridge13 : (q11EdgeS001G002082P03U / q11EdgeS001G002082Y) = q11EdgeS001G002082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082P03LogK : Int := 2
def q11EdgeS001G002082P03LogDown : Rat := ((435582871561 : Rat) / 549755813888)
def q11EdgeS001G002082P03LogUp : Rat := ((871165743123 : Rat) / 1099511627776)
def q11EdgeS001G002082P03LogY : Rat := ((-114172942327 : Rat) / 985338685449)
theorem q11EdgeS001G002082P03LogK_exact : logRed q11EdgeS001G002082P03LogArgument = q11EdgeS001G002082P03LogK := by
  have hBridge1 : q11EdgeS001G002082P03LogArgument = N3.frac (310158792936479980143504794859318136735441) (97864040793271908065352799795662001562500) := rfl
  have hInt2 : (97864040793271908065352799795662001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6155135875434508636943430245950848365839 : Int) * 310158792936479980143504794859318136735441 + (19507364482501917476478939275340551775440 : Int) * 97864040793271908065352799795662001562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082P03LogArgument.num = (310158792936479980143504794859318136735441 : Int) ∧ q11EdgeS001G002082P03LogArgument.den = (97864040793271908065352799795662001562500 : Nat) := N3.canonical hInt2 (-6155135875434508636943430245950848365839) (19507364482501917476478939275340551775440) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 310158792936479980143504794859318136735441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (310158792936479980143504794859318136735441 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 310158792936479980143504794859318136735441 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97864040793271908065352799795662001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97864040793271908065352799795662001562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97864040793271908065352799795662001562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97864040793271908065352799795662001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195728081586543816130705599591324003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310158792936479980143504794859318136735441 : Int) * 1 * (195728081586543816130705599591324003125000 : Int) = (310158792936479980143504794859318136735441 : Int) * 97864040793271908065352799795662001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G002082P03LogArgument / pow2z (1 : Int)) = N3.frac (310158792936479980143504794859318136735441) (195728081586543816130705599591324003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195728081586543816130705599591324003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195728081586543816130705599591324003124999 rfl
  have hInt41 : (4 : Int) * 195728081586543816130705599591324003125000 < (310158792936479980143504794859318136735441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147564052463264675907691986212658397706322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G002082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G002082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 310158792936479980143504794859318136735441 : Int) - (Nat.log2 97864040793271908065352799795662001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G002082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G002082P03LogDown_exact : rdn (q11EdgeS001G002082P03LogArgument / pow2z q11EdgeS001G002082P03LogK) = q11EdgeS001G002082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G002082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P03LogArgument = N3.frac (310158792936479980143504794859318136735441) (97864040793271908065352799795662001562500) := rfl
  have hInt10 : (97864040793271908065352799795662001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310158792936479980143504794859318136735441 : Int) * 1 * (391456163173087632261411199182648006250000 : Int) = (310158792936479980143504794859318136735441 : Int) * 97864040793271908065352799795662001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P03LogArgument / pow2z q11EdgeS001G002082P03LogK) = N3.frac (310158792936479980143504794859318136735441) (391456163173087632261411199182648006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391456163173087632261411199182648006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871165743122 : Int) * 391456163173087632261411199182648006250000 ≤ (310158792936479980143504794859318136735441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 258657268981366369065132070891126066709216 rfl
  have hInt18 : (310158792936479980143504794859318136735441 : Int) * 1099511627776 < ((871165743122 : Int)+1) * 391456163173087632261411199182648006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132798894191721263196279128291521939540783 rfl
  have hBridge19 : (rdn (q11EdgeS001G002082P03LogArgument / pow2z q11EdgeS001G002082P03LogK)) = N3.frac (871165743122) 1099511627776 := root129_rdn_cert (871165743122 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P03LogDown = N3.frac (435582871561) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871165743122 : Int) * 549755813888 = (435582871561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G002082P03LogArgument / pow2z q11EdgeS001G002082P03LogK)) = q11EdgeS001G002082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P03LogUp_exact : rup (q11EdgeS001G002082P03LogArgument / pow2z q11EdgeS001G002082P03LogK) = q11EdgeS001G002082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G002082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P03LogArgument = N3.frac (310158792936479980143504794859318136735441) (97864040793271908065352799795662001562500) := rfl
  have hInt10 : (97864040793271908065352799795662001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310158792936479980143504794859318136735441 : Int) * 1 * (391456163173087632261411199182648006250000 : Int) = (310158792936479980143504794859318136735441 : Int) * 97864040793271908065352799795662001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P03LogArgument / pow2z q11EdgeS001G002082P03LogK) = N3.frac (310158792936479980143504794859318136735441) (391456163173087632261411199182648006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391456163173087632261411199182648006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871165743123 : Int)-1) * 391456163173087632261411199182648006250000 < (310158792936479980143504794859318136735441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258657268981366369065132070891126066709215 rfl
  have hInt18 : (310158792936479980143504794859318136735441 : Int) * 1099511627776 ≤ (871165743123 : Int) * 391456163173087632261411199182648006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132798894191721263196279128291521939540784 rfl
  have hBridge19 : (rup (q11EdgeS001G002082P03LogArgument / pow2z q11EdgeS001G002082P03LogK)) = N3.frac (871165743123) 1099511627776 := root129_rup_cert (871165743123 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P03LogUp = N3.frac (871165743123) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871165743123 : Int) * 1099511627776 = (871165743123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G002082P03LogArgument / pow2z q11EdgeS001G002082P03LogK)) = q11EdgeS001G002082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P03LogY_exact : logCoordinate q11EdgeS001G002082P03LogDown = q11EdgeS001G002082P03LogY := by
  have hBridge1 : q11EdgeS001G002082P03LogDown = N3.frac (435582871561) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((435582871561 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-114172942327 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082P03LogDown - (1 : Rat)) = N3.frac (-114172942327) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((435582871561 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985338685449 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082P03LogDown + (1 : Rat)) = N3.frac (985338685449) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114172942327 : Int) * 549755813888 * (985338685449 : Int) = (-114172942327 : Int) * 549755813888 * (985338685449 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082P03LogDown - (1 : Rat)) / (q11EdgeS001G002082P03LogDown + (1 : Rat))) = N3.frac (-114172942327) (985338685449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082P03LogDown = ((q11EdgeS001G002082P03LogDown - (1 : Rat)) / (q11EdgeS001G002082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082P03LogDown = N3.frac (-114172942327) (985338685449) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082P03LogY = N3.frac (-114172942327) (985338685449) := rfl
  have hInt23 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114172942327 : Int) * 985338685449 = (-114172942327 : Int) * 985338685449 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082P03LogDown = q11EdgeS001G002082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082P03LogH0 : Rat := ((333634630464300585000775461023109201954936913493425803957800677280395541482855064228650583434249776848450732768338654669772 : Rat) / 332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385)
def q11EdgeS001G002082P03LogH1 : Rat := ((114958724507313938930253392243024241941046906350010116377348745897726977905677467849815630086467403 : Rat) / 342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385)
def q11EdgeS001G002082P03LogH2 : Rat := ((71152899593494675618439426166995313957874494544657321602563558120082054752 : Rat) / 352349722215865562084052621575071842612949468850821234017626471952899798385)
def q11EdgeS001G002082P03LogH3 : Rat := ((10478419795301289283408190289145932906866830608535 : Rat) / 72582656825614793979910633949884931215794516186477)
def q11EdgeS001G002082P03LogH4 : Rat := ((1199681635811381913469108 : Rat) / 10679815575465997007647611)
def q11EdgeS001G002082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P03LogP1 : Rat := ((13035460759604468174929 : Rat) / 970892325042363364331601)
def q11EdgeS001G002082P03LogP2 : Rat := ((169923237215187898430068035996723996144155041 : Rat) / 942631906826166155583254986362141963841487223201)
def q11EdgeS001G002082P03LogP3 : Rat := ((2215027690863543477874321750339325354347039573539733149824085167089 : Rat) / 915194083677572888530006809285900889903764854157977231214614212864674801)
def q11EdgeS001G002082P03LogP4 : Rat := ((28873906545689017575234589244341003151985945212096577429375030926002463038908347845711681 : Rat) / 888554911766733992502822895588314855511931272939655567791098999459525299778959313936529592686401)
def q11EdgeS001G002082P03LogP5 : Rat := ((376384675752815786811974965520591666511967881148410847903038313502738199017961300223184512242225907693206645649 : Rat) / 862691144213016399093406022673302368901288370195231924173033122781455990507951687249765340564089026264737892877367258001)
def q11EdgeS001G002082P03LogP6 : Rat := ((4906347671292281530766757372121024329969441465603221295504020462359098608465929161644419098586351105035428792227390629138105048733921 : Rat) / 837580210798432286226866618887228932664653453094626724900163316792569975961592613744920017334488461697767343775759173918436008853406135484389601)
theorem q11EdgeS001G002082P03LogH6_exact : hsum (q11EdgeS001G002082P03LogY ^ 2) 6 0 = q11EdgeS001G002082P03LogH6 := by
  have hBridge1 : q11EdgeS001G002082P03LogY = N3.frac (-114172942327) (985338685449) := rfl
  have hInt2 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114172942327 : Int) * (-114172942327 : Int) * (970892325042363364331601 : Int) = (13035460759604468174929 : Int) * 985338685449 * 985338685449 := rfl
  have hBridge6 : (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) = N3.frac (13035460759604468174929) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P03LogY ^ 2) = (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) := pow_two q11EdgeS001G002082P03LogY
  have hBridge8 : (q11EdgeS001G002082P03LogY ^ 2) = N3.frac (13035460759604468174929) (970892325042363364331601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082P03LogH5_exact : hsum (q11EdgeS001G002082P03LogY ^ 2) 5 1 = q11EdgeS001G002082P03LogH5 := by
  have hBridge1 : q11EdgeS001G002082P03LogY = N3.frac (-114172942327) (985338685449) := rfl
  have hInt2 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114172942327 : Int) * (-114172942327 : Int) * (970892325042363364331601 : Int) = (13035460759604468174929 : Int) * 985338685449 * 985338685449 := rfl
  have hBridge6 : (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) = N3.frac (13035460759604468174929) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P03LogY ^ 2) = (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) := pow_two q11EdgeS001G002082P03LogY
  have hBridge8 : (q11EdgeS001G002082P03LogY ^ 2) = N3.frac (13035460759604468174929) (970892325042363364331601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13035460759604468174929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 970892325042363364331601 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH6)) = q11EdgeS001G002082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P03LogY ^ 2) 5 0 q11EdgeS001G002082P03LogH6 q11EdgeS001G002082P03LogH5 q11EdgeS001G002082P03LogH6_exact hBridge32
theorem q11EdgeS001G002082P03LogH4_exact : hsum (q11EdgeS001G002082P03LogY ^ 2) 4 2 = q11EdgeS001G002082P03LogH4 := by
  have hBridge1 : q11EdgeS001G002082P03LogY = N3.frac (-114172942327) (985338685449) := rfl
  have hInt2 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114172942327 : Int) * (-114172942327 : Int) * (970892325042363364331601 : Int) = (13035460759604468174929 : Int) * 985338685449 * 985338685449 := rfl
  have hBridge6 : (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) = N3.frac (13035460759604468174929) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P03LogY ^ 2) = (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) := pow_two q11EdgeS001G002082P03LogY
  have hBridge8 : (q11EdgeS001G002082P03LogY ^ 2) = N3.frac (13035460759604468174929) (970892325042363364331601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P03LogH4 = N3.frac (1199681635811381913469108) (10679815575465997007647611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10679815575465997007647611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13035460759604468174929 : Int) * (1 : Int) * (10679815575465997007647611 : Int) = (13035460759604468174929 : Int) * 970892325042363364331601 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH5) = N3.frac (13035460759604468174929) (10679815575465997007647611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10679815575465997007647611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10679815575465997007647611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10679815575465997007647611 + (13035460759604468174929 : Int) * 9) * (10679815575465997007647611 : Int) = (1199681635811381913469108 : Int) * 9 * 10679815575465997007647611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH5)) = N3.frac (1199681635811381913469108) (10679815575465997007647611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10679815575465997007647611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10679815575465997007647611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1199681635811381913469108 : Int) * 10679815575465997007647611 = (1199681635811381913469108 : Int) * 10679815575465997007647611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH5)) = q11EdgeS001G002082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P03LogY ^ 2) 4 1 q11EdgeS001G002082P03LogH5 q11EdgeS001G002082P03LogH4 q11EdgeS001G002082P03LogH5_exact hBridge32
theorem q11EdgeS001G002082P03LogH3_exact : hsum (q11EdgeS001G002082P03LogY ^ 2) 3 3 = q11EdgeS001G002082P03LogH3 := by
  have hBridge1 : q11EdgeS001G002082P03LogY = N3.frac (-114172942327) (985338685449) := rfl
  have hInt2 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114172942327 : Int) * (-114172942327 : Int) * (970892325042363364331601 : Int) = (13035460759604468174929 : Int) * 985338685449 * 985338685449 := rfl
  have hBridge6 : (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) = N3.frac (13035460759604468174929) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P03LogY ^ 2) = (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) := pow_two q11EdgeS001G002082P03LogY
  have hBridge8 : (q11EdgeS001G002082P03LogY ^ 2) = N3.frac (13035460759604468174929) (970892325042363364331601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P03LogH3 = N3.frac (10478419795301289283408190289145932906866830608535) (72582656825614793979910633949884931215794516186477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P03LogH4 = N3.frac (1199681635811381913469108) (10679815575465997007647611) := rfl
  have hInt19 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10679815575465997007647611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10368950975087827711415804849983561602256359455211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13035460759604468174929 : Int) * (1199681635811381913469108 : Int) * (10368950975087827711415804849983561602256359455211 : Int) = (15638402887637367427483634166053043515781593332 : Int) * 970892325042363364331601 * 10679815575465997007647611 := rfl
  have hBridge23 : ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH4) = N3.frac (15638402887637367427483634166053043515781593332) (10368950975087827711415804849983561602256359455211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10368950975087827711415804849983561602256359455211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72582656825614793979910633949884931215794516186477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10368950975087827711415804849983561602256359455211 + (15638402887637367427483634166053043515781593332 : Int) * 7) * (72582656825614793979910633949884931215794516186477 : Int) = (10478419795301289283408190289145932906866830608535 : Int) * 7 * 10368950975087827711415804849983561602256359455211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH4)) = N3.frac (10478419795301289283408190289145932906866830608535) (72582656825614793979910633949884931215794516186477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72582656825614793979910633949884931215794516186477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72582656825614793979910633949884931215794516186477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10478419795301289283408190289145932906866830608535 : Int) * 72582656825614793979910633949884931215794516186477 = (10478419795301289283408190289145932906866830608535 : Int) * 72582656825614793979910633949884931215794516186477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH4)) = q11EdgeS001G002082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P03LogY ^ 2) 3 2 q11EdgeS001G002082P03LogH4 q11EdgeS001G002082P03LogH3 q11EdgeS001G002082P03LogH4_exact hBridge32
theorem q11EdgeS001G002082P03LogH2_exact : hsum (q11EdgeS001G002082P03LogY ^ 2) 2 4 = q11EdgeS001G002082P03LogH2 := by
  have hBridge1 : q11EdgeS001G002082P03LogY = N3.frac (-114172942327) (985338685449) := rfl
  have hInt2 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114172942327 : Int) * (-114172942327 : Int) * (970892325042363364331601 : Int) = (13035460759604468174929 : Int) * 985338685449 * 985338685449 := rfl
  have hBridge6 : (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) = N3.frac (13035460759604468174929) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P03LogY ^ 2) = (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) := pow_two q11EdgeS001G002082P03LogY
  have hBridge8 : (q11EdgeS001G002082P03LogY ^ 2) = N3.frac (13035460759604468174929) (970892325042363364331601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P03LogH2 = N3.frac (71152899593494675618439426166995313957874494544657321602563558120082054752) (352349722215865562084052621575071842612949468850821234017626471952899798385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P03LogH3 = N3.frac (10478419795301289283408190289145932906866830608535) (72582656825614793979910633949884931215794516186477) := rfl
  have hInt19 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72582656825614793979910633949884931215794516186477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70469944443173112416810524315014368522589893770164246803525294390579959677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13035460759604468174929 : Int) * (10478419795301289283408190289145932906866830608535 : Int) * (70469944443173112416810524315014368522589893770164246803525294390579959677 : Int) = (136591030064312640325780370396189087056920154898614959807652745900419015 : Int) * 970892325042363364331601 * 72582656825614793979910633949884931215794516186477 := rfl
  have hBridge23 : ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH3) = N3.frac (136591030064312640325780370396189087056920154898614959807652745900419015) (70469944443173112416810524315014368522589893770164246803525294390579959677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70469944443173112416810524315014368522589893770164246803525294390579959677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (352349722215865562084052621575071842612949468850821234017626471952899798385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70469944443173112416810524315014368522589893770164246803525294390579959677 + (136591030064312640325780370396189087056920154898614959807652745900419015 : Int) * 5) * (352349722215865562084052621575071842612949468850821234017626471952899798385 : Int) = (71152899593494675618439426166995313957874494544657321602563558120082054752 : Int) * 5 * 70469944443173112416810524315014368522589893770164246803525294390579959677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH3)) = N3.frac (71152899593494675618439426166995313957874494544657321602563558120082054752) (352349722215865562084052621575071842612949468850821234017626471952899798385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352349722215865562084052621575071842612949468850821234017626471952899798385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352349722215865562084052621575071842612949468850821234017626471952899798385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71152899593494675618439426166995313957874494544657321602563558120082054752 : Int) * 352349722215865562084052621575071842612949468850821234017626471952899798385 = (71152899593494675618439426166995313957874494544657321602563558120082054752 : Int) * 352349722215865562084052621575071842612949468850821234017626471952899798385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH3)) = q11EdgeS001G002082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P03LogY ^ 2) 2 3 q11EdgeS001G002082P03LogH3 q11EdgeS001G002082P03LogH2 q11EdgeS001G002082P03LogH3_exact hBridge32
theorem q11EdgeS001G002082P03LogH1_exact : hsum (q11EdgeS001G002082P03LogY ^ 2) 1 5 = q11EdgeS001G002082P03LogH1 := by
  have hBridge1 : q11EdgeS001G002082P03LogY = N3.frac (-114172942327) (985338685449) := rfl
  have hInt2 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114172942327 : Int) * (-114172942327 : Int) * (970892325042363364331601 : Int) = (13035460759604468174929 : Int) * 985338685449 * 985338685449 := rfl
  have hBridge6 : (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) = N3.frac (13035460759604468174929) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P03LogY ^ 2) = (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) := pow_two q11EdgeS001G002082P03LogY
  have hBridge8 : (q11EdgeS001G002082P03LogY ^ 2) = N3.frac (13035460759604468174929) (970892325042363364331601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P03LogH1 = N3.frac (114958724507313938930253392243024241941046906350010116377348745897726977905677467849815630086467403) (342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P03LogH2 = N3.frac (71152899593494675618439426166995313957874494544657321602563558120082054752) (352349722215865562084052621575071842612949468850821234017626471952899798385) := rfl
  have hInt19 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352349722215865562084052621575071842612949468850821234017626471952899798385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13035460759604468174929 : Int) * (71152899593494675618439426166995313957874494544657321602563558120082054752 : Int) * (342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385 : Int) = (927510830583076559057787309190502150349059656087651844157707633754564434044355894627665691712608 : Int) * 970892325042363364331601 * 352349722215865562084052621575071842612949468850821234017626471952899798385 := rfl
  have hBridge23 : ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH2) = N3.frac (927510830583076559057787309190502150349059656087651844157707633754564434044355894627665691712608) (342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385 + (927510830583076559057787309190502150349059656087651844157707633754564434044355894627665691712608 : Int) * 3) * (342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385 : Int) = (114958724507313938930253392243024241941046906350010116377348745897726977905677467849815630086467403 : Int) * 3 * 342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH2)) = N3.frac (114958724507313938930253392243024241941046906350010116377348745897726977905677467849815630086467403) (342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114958724507313938930253392243024241941046906350010116377348745897726977905677467849815630086467403 : Int) * 342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385 = (114958724507313938930253392243024241941046906350010116377348745897726977905677467849815630086467403 : Int) * 342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH2)) = q11EdgeS001G002082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P03LogY ^ 2) 1 4 q11EdgeS001G002082P03LogH2 q11EdgeS001G002082P03LogH1 q11EdgeS001G002082P03LogH2_exact hBridge32
theorem q11EdgeS001G002082P03LogH0_exact : hsum (q11EdgeS001G002082P03LogY ^ 2) 0 6 = q11EdgeS001G002082P03LogH0 := by
  have hBridge1 : q11EdgeS001G002082P03LogY = N3.frac (-114172942327) (985338685449) := rfl
  have hInt2 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114172942327 : Int) * (-114172942327 : Int) * (970892325042363364331601 : Int) = (13035460759604468174929 : Int) * 985338685449 * 985338685449 := rfl
  have hBridge6 : (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) = N3.frac (13035460759604468174929) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P03LogY ^ 2) = (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) := pow_two q11EdgeS001G002082P03LogY
  have hBridge8 : (q11EdgeS001G002082P03LogY ^ 2) = N3.frac (13035460759604468174929) (970892325042363364331601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P03LogH0 = N3.frac (333634630464300585000775461023109201954936913493425803957800677280395541482855064228650583434249776848450732768338654669772) (332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P03LogH1 = N3.frac (114958724507313938930253392243024241941046906350010116377348745897726977905677467849815630086467403) (342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385) := rfl
  have hInt19 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13035460759604468174929 : Int) * (114958724507313938930253392243024241941046906350010116377348745897726977905677467849815630086467403 : Int) * (332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385 : Int) = (1498539942289271349814142293887789927940890968261513151182925009534985137293664637490927317075501736526644010552260339387 : Int) * 970892325042363364331601 * 342093641030192587113586814801501219372093540081767393599573114791917240414899335865563893184264385 := rfl
  have hBridge23 : ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH1) = N3.frac (1498539942289271349814142293887789927940890968261513151182925009534985137293664637490927317075501736526644010552260339387) (332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385 + (1498539942289271349814142293887789927940890968261513151182925009534985137293664637490927317075501736526644010552260339387 : Int) * 1) * (332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385 : Int) = (333634630464300585000775461023109201954936913493425803957800677280395541482855064228650583434249776848450732768338654669772 : Int) * 1 * 332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH1)) = N3.frac (333634630464300585000775461023109201954936913493425803957800677280395541482855064228650583434249776848450732768338654669772) (332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (333634630464300585000775461023109201954936913493425803957800677280395541482855064228650583434249776848450732768338654669772 : Int) * 332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385 = (333634630464300585000775461023109201954936913493425803957800677280395541482855064228650583434249776848450732768338654669772 : Int) * 332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P03LogY ^ 2) * q11EdgeS001G002082P03LogH1)) = q11EdgeS001G002082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P03LogY ^ 2) 0 5 q11EdgeS001G002082P03LogH1 q11EdgeS001G002082P03LogH0 q11EdgeS001G002082P03LogH1_exact hBridge32
theorem q11EdgeS001G002082P03LogP0_exact : (q11EdgeS001G002082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P03LogP0 := by
  have hBridge1 : q11EdgeS001G002082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082P03LogP1_exact : (q11EdgeS001G002082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P03LogP1 := by
  have hBridge1 : q11EdgeS001G002082P03LogP1 = N3.frac (13035460759604468174929) (970892325042363364331601) := rfl
  have hBridge2 : q11EdgeS001G002082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P03LogY = N3.frac (-114172942327) (985338685449) := rfl
  have hInt4 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114172942327 : Int) * (-114172942327 : Int) * (970892325042363364331601 : Int) = (13035460759604468174929 : Int) * 985338685449 * 985338685449 := rfl
  have hBridge8 : (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) = N3.frac (13035460759604468174929) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P03LogY ^ 2) = (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) := pow_two q11EdgeS001G002082P03LogY
  have hBridge10 : (q11EdgeS001G002082P03LogY ^ 2) = N3.frac (13035460759604468174929) (970892325042363364331601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13035460759604468174929 : Int) * (970892325042363364331601 : Int) = (13035460759604468174929 : Int) * 1 * 970892325042363364331601 := rfl
  have hBridge15 : (q11EdgeS001G002082P03LogP0 * (q11EdgeS001G002082P03LogY ^ 2)) = N3.frac (13035460759604468174929) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13035460759604468174929 : Int) * 970892325042363364331601 = (13035460759604468174929 : Int) * 970892325042363364331601 := rfl
  have hBridge19 : (q11EdgeS001G002082P03LogP0 * (q11EdgeS001G002082P03LogY ^ 2)) = q11EdgeS001G002082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P03LogY ^ 2) 0 q11EdgeS001G002082P03LogP0 q11EdgeS001G002082P03LogP1 q11EdgeS001G002082P03LogP0_exact hBridge19
theorem q11EdgeS001G002082P03LogP2_exact : (q11EdgeS001G002082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P03LogP2 := by
  have hBridge1 : q11EdgeS001G002082P03LogP2 = N3.frac (169923237215187898430068035996723996144155041) (942631906826166155583254986362141963841487223201) := rfl
  have hBridge2 : q11EdgeS001G002082P03LogP1 = N3.frac (13035460759604468174929) (970892325042363364331601) := rfl
  have hBridge3 : q11EdgeS001G002082P03LogY = N3.frac (-114172942327) (985338685449) := rfl
  have hInt4 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114172942327 : Int) * (-114172942327 : Int) * (970892325042363364331601 : Int) = (13035460759604468174929 : Int) * 985338685449 * 985338685449 := rfl
  have hBridge8 : (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) = N3.frac (13035460759604468174929) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P03LogY ^ 2) = (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) := pow_two q11EdgeS001G002082P03LogY
  have hBridge10 : (q11EdgeS001G002082P03LogY ^ 2) = N3.frac (13035460759604468174929) (970892325042363364331601) := hBridge9.trans hBridge8
  have hInt11 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (942631906826166155583254986362141963841487223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13035460759604468174929 : Int) * (13035460759604468174929 : Int) * (942631906826166155583254986362141963841487223201 : Int) = (169923237215187898430068035996723996144155041 : Int) * 970892325042363364331601 * 970892325042363364331601 := rfl
  have hBridge15 : (q11EdgeS001G002082P03LogP1 * (q11EdgeS001G002082P03LogY ^ 2)) = N3.frac (169923237215187898430068035996723996144155041) (942631906826166155583254986362141963841487223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (942631906826166155583254986362141963841487223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (942631906826166155583254986362141963841487223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169923237215187898430068035996723996144155041 : Int) * 942631906826166155583254986362141963841487223201 = (169923237215187898430068035996723996144155041 : Int) * 942631906826166155583254986362141963841487223201 := rfl
  have hBridge19 : (q11EdgeS001G002082P03LogP1 * (q11EdgeS001G002082P03LogY ^ 2)) = q11EdgeS001G002082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P03LogY ^ 2) 1 q11EdgeS001G002082P03LogP1 q11EdgeS001G002082P03LogP2 q11EdgeS001G002082P03LogP1_exact hBridge19
theorem q11EdgeS001G002082P03LogP3_exact : (q11EdgeS001G002082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P03LogP3 := by
  have hBridge1 : q11EdgeS001G002082P03LogP3 = N3.frac (2215027690863543477874321750339325354347039573539733149824085167089) (915194083677572888530006809285900889903764854157977231214614212864674801) := rfl
  have hBridge2 : q11EdgeS001G002082P03LogP2 = N3.frac (169923237215187898430068035996723996144155041) (942631906826166155583254986362141963841487223201) := rfl
  have hBridge3 : q11EdgeS001G002082P03LogY = N3.frac (-114172942327) (985338685449) := rfl
  have hInt4 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114172942327 : Int) * (-114172942327 : Int) * (970892325042363364331601 : Int) = (13035460759604468174929 : Int) * 985338685449 * 985338685449 := rfl
  have hBridge8 : (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) = N3.frac (13035460759604468174929) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P03LogY ^ 2) = (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) := pow_two q11EdgeS001G002082P03LogY
  have hBridge10 : (q11EdgeS001G002082P03LogY ^ 2) = N3.frac (13035460759604468174929) (970892325042363364331601) := hBridge9.trans hBridge8
  have hInt11 : (942631906826166155583254986362141963841487223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (915194083677572888530006809285900889903764854157977231214614212864674801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169923237215187898430068035996723996144155041 : Int) * (13035460759604468174929 : Int) * (915194083677572888530006809285900889903764854157977231214614212864674801 : Int) = (2215027690863543477874321750339325354347039573539733149824085167089 : Int) * 942631906826166155583254986362141963841487223201 * 970892325042363364331601 := rfl
  have hBridge15 : (q11EdgeS001G002082P03LogP2 * (q11EdgeS001G002082P03LogY ^ 2)) = N3.frac (2215027690863543477874321750339325354347039573539733149824085167089) (915194083677572888530006809285900889903764854157977231214614212864674801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (915194083677572888530006809285900889903764854157977231214614212864674801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (915194083677572888530006809285900889903764854157977231214614212864674801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2215027690863543477874321750339325354347039573539733149824085167089 : Int) * 915194083677572888530006809285900889903764854157977231214614212864674801 = (2215027690863543477874321750339325354347039573539733149824085167089 : Int) * 915194083677572888530006809285900889903764854157977231214614212864674801 := rfl
  have hBridge19 : (q11EdgeS001G002082P03LogP2 * (q11EdgeS001G002082P03LogY ^ 2)) = q11EdgeS001G002082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P03LogY ^ 2) 2 q11EdgeS001G002082P03LogP2 q11EdgeS001G002082P03LogP3 q11EdgeS001G002082P03LogP2_exact hBridge19
theorem q11EdgeS001G002082P03LogP4_exact : (q11EdgeS001G002082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P03LogP4 := by
  have hBridge1 : q11EdgeS001G002082P03LogP4 = N3.frac (28873906545689017575234589244341003151985945212096577429375030926002463038908347845711681) (888554911766733992502822895588314855511931272939655567791098999459525299778959313936529592686401) := rfl
  have hBridge2 : q11EdgeS001G002082P03LogP3 = N3.frac (2215027690863543477874321750339325354347039573539733149824085167089) (915194083677572888530006809285900889903764854157977231214614212864674801) := rfl
  have hBridge3 : q11EdgeS001G002082P03LogY = N3.frac (-114172942327) (985338685449) := rfl
  have hInt4 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114172942327 : Int) * (-114172942327 : Int) * (970892325042363364331601 : Int) = (13035460759604468174929 : Int) * 985338685449 * 985338685449 := rfl
  have hBridge8 : (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) = N3.frac (13035460759604468174929) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P03LogY ^ 2) = (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) := pow_two q11EdgeS001G002082P03LogY
  have hBridge10 : (q11EdgeS001G002082P03LogY ^ 2) = N3.frac (13035460759604468174929) (970892325042363364331601) := hBridge9.trans hBridge8
  have hInt11 : (915194083677572888530006809285900889903764854157977231214614212864674801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888554911766733992502822895588314855511931272939655567791098999459525299778959313936529592686401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2215027690863543477874321750339325354347039573539733149824085167089 : Int) * (13035460759604468174929 : Int) * (888554911766733992502822895588314855511931272939655567791098999459525299778959313936529592686401 : Int) = (28873906545689017575234589244341003151985945212096577429375030926002463038908347845711681 : Int) * 915194083677572888530006809285900889903764854157977231214614212864674801 * 970892325042363364331601 := rfl
  have hBridge15 : (q11EdgeS001G002082P03LogP3 * (q11EdgeS001G002082P03LogY ^ 2)) = N3.frac (28873906545689017575234589244341003151985945212096577429375030926002463038908347845711681) (888554911766733992502822895588314855511931272939655567791098999459525299778959313936529592686401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888554911766733992502822895588314855511931272939655567791098999459525299778959313936529592686401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888554911766733992502822895588314855511931272939655567791098999459525299778959313936529592686401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28873906545689017575234589244341003151985945212096577429375030926002463038908347845711681 : Int) * 888554911766733992502822895588314855511931272939655567791098999459525299778959313936529592686401 = (28873906545689017575234589244341003151985945212096577429375030926002463038908347845711681 : Int) * 888554911766733992502822895588314855511931272939655567791098999459525299778959313936529592686401 := rfl
  have hBridge19 : (q11EdgeS001G002082P03LogP3 * (q11EdgeS001G002082P03LogY ^ 2)) = q11EdgeS001G002082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P03LogY ^ 2) 3 q11EdgeS001G002082P03LogP3 q11EdgeS001G002082P03LogP4 q11EdgeS001G002082P03LogP3_exact hBridge19
theorem q11EdgeS001G002082P03LogP5_exact : (q11EdgeS001G002082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P03LogP5 := by
  have hBridge1 : q11EdgeS001G002082P03LogP5 = N3.frac (376384675752815786811974965520591666511967881148410847903038313502738199017961300223184512242225907693206645649) (862691144213016399093406022673302368901288370195231924173033122781455990507951687249765340564089026264737892877367258001) := rfl
  have hBridge2 : q11EdgeS001G002082P03LogP4 = N3.frac (28873906545689017575234589244341003151985945212096577429375030926002463038908347845711681) (888554911766733992502822895588314855511931272939655567791098999459525299778959313936529592686401) := rfl
  have hBridge3 : q11EdgeS001G002082P03LogY = N3.frac (-114172942327) (985338685449) := rfl
  have hInt4 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114172942327 : Int) * (-114172942327 : Int) * (970892325042363364331601 : Int) = (13035460759604468174929 : Int) * 985338685449 * 985338685449 := rfl
  have hBridge8 : (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) = N3.frac (13035460759604468174929) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P03LogY ^ 2) = (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) := pow_two q11EdgeS001G002082P03LogY
  have hBridge10 : (q11EdgeS001G002082P03LogY ^ 2) = N3.frac (13035460759604468174929) (970892325042363364331601) := hBridge9.trans hBridge8
  have hInt11 : (888554911766733992502822895588314855511931272939655567791098999459525299778959313936529592686401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (862691144213016399093406022673302368901288370195231924173033122781455990507951687249765340564089026264737892877367258001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28873906545689017575234589244341003151985945212096577429375030926002463038908347845711681 : Int) * (13035460759604468174929 : Int) * (862691144213016399093406022673302368901288370195231924173033122781455990507951687249765340564089026264737892877367258001 : Int) = (376384675752815786811974965520591666511967881148410847903038313502738199017961300223184512242225907693206645649 : Int) * 888554911766733992502822895588314855511931272939655567791098999459525299778959313936529592686401 * 970892325042363364331601 := rfl
  have hBridge15 : (q11EdgeS001G002082P03LogP4 * (q11EdgeS001G002082P03LogY ^ 2)) = N3.frac (376384675752815786811974965520591666511967881148410847903038313502738199017961300223184512242225907693206645649) (862691144213016399093406022673302368901288370195231924173033122781455990507951687249765340564089026264737892877367258001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (862691144213016399093406022673302368901288370195231924173033122781455990507951687249765340564089026264737892877367258001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (862691144213016399093406022673302368901288370195231924173033122781455990507951687249765340564089026264737892877367258001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (376384675752815786811974965520591666511967881148410847903038313502738199017961300223184512242225907693206645649 : Int) * 862691144213016399093406022673302368901288370195231924173033122781455990507951687249765340564089026264737892877367258001 = (376384675752815786811974965520591666511967881148410847903038313502738199017961300223184512242225907693206645649 : Int) * 862691144213016399093406022673302368901288370195231924173033122781455990507951687249765340564089026264737892877367258001 := rfl
  have hBridge19 : (q11EdgeS001G002082P03LogP4 * (q11EdgeS001G002082P03LogY ^ 2)) = q11EdgeS001G002082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P03LogY ^ 2) 4 q11EdgeS001G002082P03LogP4 q11EdgeS001G002082P03LogP5 q11EdgeS001G002082P03LogP4_exact hBridge19
theorem q11EdgeS001G002082P03LogP6_exact : (q11EdgeS001G002082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P03LogP6 := by
  have hBridge1 : q11EdgeS001G002082P03LogP6 = N3.frac (4906347671292281530766757372121024329969441465603221295504020462359098608465929161644419098586351105035428792227390629138105048733921) (837580210798432286226866618887228932664653453094626724900163316792569975961592613744920017334488461697767343775759173918436008853406135484389601) := rfl
  have hBridge2 : q11EdgeS001G002082P03LogP5 = N3.frac (376384675752815786811974965520591666511967881148410847903038313502738199017961300223184512242225907693206645649) (862691144213016399093406022673302368901288370195231924173033122781455990507951687249765340564089026264737892877367258001) := rfl
  have hBridge3 : q11EdgeS001G002082P03LogY = N3.frac (-114172942327) (985338685449) := rfl
  have hInt4 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114172942327 : Int) * (-114172942327 : Int) * (970892325042363364331601 : Int) = (13035460759604468174929 : Int) * 985338685449 * 985338685449 := rfl
  have hBridge8 : (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) = N3.frac (13035460759604468174929) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P03LogY ^ 2) = (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) := pow_two q11EdgeS001G002082P03LogY
  have hBridge10 : (q11EdgeS001G002082P03LogY ^ 2) = N3.frac (13035460759604468174929) (970892325042363364331601) := hBridge9.trans hBridge8
  have hInt11 : (862691144213016399093406022673302368901288370195231924173033122781455990507951687249765340564089026264737892877367258001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (837580210798432286226866618887228932664653453094626724900163316792569975961592613744920017334488461697767343775759173918436008853406135484389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (376384675752815786811974965520591666511967881148410847903038313502738199017961300223184512242225907693206645649 : Int) * (13035460759604468174929 : Int) * (837580210798432286226866618887228932664653453094626724900163316792569975961592613744920017334488461697767343775759173918436008853406135484389601 : Int) = (4906347671292281530766757372121024329969441465603221295504020462359098608465929161644419098586351105035428792227390629138105048733921 : Int) * 862691144213016399093406022673302368901288370195231924173033122781455990507951687249765340564089026264737892877367258001 * 970892325042363364331601 := rfl
  have hBridge15 : (q11EdgeS001G002082P03LogP5 * (q11EdgeS001G002082P03LogY ^ 2)) = N3.frac (4906347671292281530766757372121024329969441465603221295504020462359098608465929161644419098586351105035428792227390629138105048733921) (837580210798432286226866618887228932664653453094626724900163316792569975961592613744920017334488461697767343775759173918436008853406135484389601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (837580210798432286226866618887228932664653453094626724900163316792569975961592613744920017334488461697767343775759173918436008853406135484389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (837580210798432286226866618887228932664653453094626724900163316792569975961592613744920017334488461697767343775759173918436008853406135484389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4906347671292281530766757372121024329969441465603221295504020462359098608465929161644419098586351105035428792227390629138105048733921 : Int) * 837580210798432286226866618887228932664653453094626724900163316792569975961592613744920017334488461697767343775759173918436008853406135484389601 = (4906347671292281530766757372121024329969441465603221295504020462359098608465929161644419098586351105035428792227390629138105048733921 : Int) * 837580210798432286226866618887228932664653453094626724900163316792569975961592613744920017334488461697767343775759173918436008853406135484389601 := rfl
  have hBridge19 : (q11EdgeS001G002082P03LogP5 * (q11EdgeS001G002082P03LogY ^ 2)) = q11EdgeS001G002082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P03LogY ^ 2) 5 q11EdgeS001G002082P03LogP5 q11EdgeS001G002082P03LogP6 q11EdgeS001G002082P03LogP5_exact hBridge19
def q11EdgeS001G002082P03LogPositive : QI := ⟨((634146203809 : Rat) / 549755813888), ((1268292407623 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082P03LogPositive_exact : logPos q11EdgeS001G002082P03LogArgument q11EdgeS001G002082P03LogK = q11EdgeS001G002082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082P03LogArgument q11EdgeS001G002082P03LogK q11EdgeS001G002082P03LogDown q11EdgeS001G002082P03LogUp q11EdgeS001G002082P03LogY q11EdgeS001G002082P03LogH0 q11EdgeS001G002082P03LogP6 q11EdgeS001G002082P03LogPositive
    q11EdgeS001G002082P03LogDown_exact q11EdgeS001G002082P03LogUp_exact q11EdgeS001G002082P03LogY_exact q11EdgeS001G002082P03LogH0_exact q11EdgeS001G002082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P03LogDown = N3.frac (435582871561) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G002082P03LogUp = N3.frac (871165743123) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G002082P03LogY = N3.frac (-114172942327) (985338685449) := rfl
  have hBridge7 : q11EdgeS001G002082P03LogH0 = N3.frac (333634630464300585000775461023109201954936913493425803957800677280395541482855064228650583434249776848450732768338654669772) (332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385) := rfl
  have hBridge8 : q11EdgeS001G002082P03LogP6 = N3.frac (4906347671292281530766757372121024329969441465603221295504020462359098608465929161644419098586351105035428792227390629138105048733921) (837580210798432286226866618887228932664653453094626724900163316792569975961592613744920017334488461697767343775759173918436008853406135484389601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (435582871561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435582871560 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985338685449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985338685448 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114172942327 : Int) * 1 < (0 : Int) * 985338685449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114172942326 rfl
  have hBridge16 : q11EdgeS001G002082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G002082P03LogY) = N3.frac (114172942327) (985338685449) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114172942327) (985338685449))
  have hInt18 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (327266538825128695992343854611798529309943859335296975826149091892396875177520264859069861599979391751222758961674445152639102498067865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114172942327 : Int) * (333634630464300585000775461023109201954936913493425803957800677280395541482855064228650583434249776848450732768338654669772 : Int) * (327266538825128695992343854611798529309943859335296975826149091892396875177520264859069861599979391751222758961674445152639102498067865 : Int) = (-38092047422290547923685897961668283329024007877208292408927585068896139365469947307477603803473501368630785331660418271216647786239444 : Int) * 985338685449 * 332136090522011313650961318729221412026996022525164290806617752270860556345561399591159656117174275111924088757786394330385 := rfl
  have hBridge22 : (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogH0) = N3.frac (-38092047422290547923685897961668283329024007877208292408927585068896139365469947307477603803473501368630785331660418271216647786239444) (327266538825128695992343854611798529309943859335296975826149091892396875177520264859069861599979391751222758961674445152639102498067865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (327266538825128695992343854611798529309943859335296975826149091892396875177520264859069861599979391751222758961674445152639102498067865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (327266538825128695992343854611798529309943859335296975826149091892396875177520264859069861599979391751222758961674445152639102498067865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38092047422290547923685897961668283329024007877208292408927585068896139365469947307477603803473501368630785331660418271216647786239444 : Int) * (327266538825128695992343854611798529309943859335296975826149091892396875177520264859069861599979391751222758961674445152639102498067865 : Int) = (-76184094844581095847371795923336566658048015754416584817855170137792278730939894614955207606947002737261570663320836542433295572478888 : Int) * 1 * 327266538825128695992343854611798529309943859335296975826149091892396875177520264859069861599979391751222758961674445152639102498067865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogH0)) = N3.frac (-76184094844581095847371795923336566658048015754416584817855170137792278730939894614955207606947002737261570663320836542433295572478888) (327266538825128695992343854611798529309943859335296975826149091892396875177520264859069861599979391751222758961674445152639102498067865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (837580210798432286226866618887228932664653453094626724900163316792569975961592613744920017334488461697767343775759173918436008853406135484389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (825300183866223583620820462440601431686108970219398078118471078333802647124341195739887498882011153780136261254247016660793903309641327284299642309505615849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114172942327 : Int) * (4906347671292281530766757372121024329969441465603221295504020462359098608465929161644419098586351105035428792227390629138105048733921 : Int) * (825300183866223583620820462440601431686108970219398078118471078333802647124341195739887498882011153780136261254247016660793903309641327284299642309505615849 : Int) = (560172149710664412772480265535975788489764858124718939236998752645553239788086484116895722224316791944582730786693136170285113447165486701574167 : Int) * 985338685449 * 837580210798432286226866618887228932664653453094626724900163316792569975961592613744920017334488461697767343775759173918436008853406135484389601 := rfl
  have hBridge32 : ((-q11EdgeS001G002082P03LogY) * q11EdgeS001G002082P03LogP6) = N3.frac (560172149710664412772480265535975788489764858124718939236998752645553239788086484116895722224316791944582730786693136170285113447165486701574167) (825300183866223583620820462440601431686108970219398078118471078333802647124341195739887498882011153780136261254247016660793903309641327284299642309505615849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985338685449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114172942327 : Int) * (-114172942327 : Int) * (970892325042363364331601 : Int) = (13035460759604468174929 : Int) * 985338685449 * 985338685449 := rfl
  have hBridge37 : (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) = N3.frac (13035460759604468174929) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G002082P03LogY ^ 2) = (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogY) := pow_two q11EdgeS001G002082P03LogY
  have hBridge39 : (q11EdgeS001G002082P03LogY ^ 2) = N3.frac (13035460759604468174929) (970892325042363364331601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 970892325042363364331601 - (13035460759604468174929 : Int) * 1) * (970892325042363364331601 : Int) = (957856864282758896156672 : Int) * 1 * 970892325042363364331601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G002082P03LogY ^ 2)) = N3.frac (957856864282758896156672) (970892325042363364331601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (825300183866223583620820462440601431686108970219398078118471078333802647124341195739887498882011153780136261254247016660793903309641327284299642309505615849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (970892325042363364331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (814219482243401408848945150378323668897569003196903253104400959488361946110312015424335316691067343471004830793185988211354900149065179241075701576764489728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (957856864282758896156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (560172149710664412772480265535975788489764858124718939236998752645553239788086484116895722224316791944582730786693136170285113447165486701574167 : Int) * 970892325042363364331601 * (814219482243401408848945150378323668897569003196903253104400959488361946110312015424335316691067343471004830793185988211354900149065179241075701576764489728 : Int) = (560172149710664412772480265535975788489764858124718939236998752645553239788086484116895722224316791944582730786693136170285113447165486701574167 : Int) * 825300183866223583620820462440601431686108970219398078118471078333802647124341195739887498882011153780136261254247016660793903309641327284299642309505615849 * (957856864282758896156672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G002082P03LogY) * q11EdgeS001G002082P03LogP6) / ((1 : Rat) - (q11EdgeS001G002082P03LogY ^ 2))) = N3.frac (560172149710664412772480265535975788489764858124718939236998752645553239788086484116895722224316791944582730786693136170285113447165486701574167) (814219482243401408848945150378323668897569003196903253104400959488361946110312015424335316691067343471004830793185988211354900149065179241075701576764489728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (814219482243401408848945150378323668897569003196903253104400959488361946110312015424335316691067343471004830793185988211354900149065179241075701576764489728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (407109741121700704424472575189161834448784501598451626552200479744180973055156007712167658345533671735502415396592994105677450074532589620537850788382244864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (560172149710664412772480265535975788489764858124718939236998752645553239788086484116895722224316791944582730786693136170285113447165486701574167 : Int) * (407109741121700704424472575189161834448784501598451626552200479744180973055156007712167658345533671735502415396592994105677450074532589620537850788382244864 : Int) = (560172149710664412772480265535975788489764858124718939236998752645553239788086484116895722224316791944582730786693136170285113447165486701574167 : Int) * 1 * 814219482243401408848945150378323668897569003196903253104400959488361946110312015424335316691067343471004830793185988211354900149065179241075701576764489728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G002082P03LogY) * q11EdgeS001G002082P03LogP6) / ((1 : Rat) - (q11EdgeS001G002082P03LogY ^ 2)))) = N3.frac (560172149710664412772480265535975788489764858124718939236998752645553239788086484116895722224316791944582730786693136170285113447165486701574167) (407109741121700704424472575189161834448784501598451626552200479744180973055156007712167658345533671735502415396592994105677450074532589620537850788382244864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G002082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G002082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G002082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G002082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((871165743123 : Int) * 549755813888 - (435582871561 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G002082P03LogUp - q11EdgeS001G002082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871165743122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (435582871561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (871165743122 : Int) = (1 : Int) * 1099511627776 * (435582871561 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G002082P03LogUp - q11EdgeS001G002082P03LogDown) / q11EdgeS001G002082P03LogDown) = N3.frac (1) (871165743122) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (327266538825128695992343854611798529309943859335296975826149091892396875177520264859069861599979391751222758961674445152639102498067865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (407109741121700704424472575189161834448784501598451626552200479744180973055156007712167658345533671735502415396592994105677450074532589620537850788382244864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (156737250331854771203421941447827306262782033115403876222597184701509674626235062969184548463030463618168429927688302730685818278695047003907072553527164272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76184094844581095847371795923336566658048015754416584817855170137792278730939894614955207606947002737261570663320836542433295572478888 : Int) * 407109741121700704424472575189161834448784501598451626552200479744180973055156007712167658345533671735502415396592994105677450074532589620537850788382244864 - (560172149710664412772480265535975788489764858124718939236998752645553239788086484116895722224316791944582730786693136170285113447165486701574167 : Int) * 327266538825128695992343854611798529309943859335296975826149091892396875177520264859069861599979391751222758961674445152639102498067865) * (156737250331854771203421941447827306262782033115403876222597184701509674626235062969184548463030463618168429927688302730685818278695047003907072553527164272640 : Int) = (-36486729098241039490136569717386600462743458162323118022567968714523846600403190525060673394322052561865453331886442807968172687294764907866738531439636224663 : Int) * 327266538825128695992343854611798529309943859335296975826149091892396875177520264859069861599979391751222758961674445152639102498067865 * 407109741121700704424472575189161834448784501598451626552200479744180973055156007712167658345533671735502415396592994105677450074532589620537850788382244864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P03LogY) * q11EdgeS001G002082P03LogP6) / ((1 : Rat) - (q11EdgeS001G002082P03LogY ^ 2))))) = N3.frac (-36486729098241039490136569717386600462743458162323118022567968714523846600403190525060673394322052561865453331886442807968172687294764907866738531439636224663) (156737250331854771203421941447827306262782033115403876222597184701509674626235062969184548463030463618168429927688302730685818278695047003907072553527164272640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G002082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (156737250331854771203421941447827306262782033115403876222597184701509674626235062969184548463030463618168429927688302730685818278695047003907072553527164272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14947629006562687988607591767103891969946101485767734167346685857916800940154558464926199766448065149132578842896299622601110294217590999975878959038464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-36486729098241039490136569717386600462743458162323118022567968714523846600403190525060673394322052561865453331886442807968172687294764907866738531439636224663 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 156737250331854771203421941447827306262782033115403876222597184701509674626235062969184548463030463618168429927688302730685818278695047003907072553527164272640) * (14947629006562687988607591767103891969946101485767734167346685857916800940154558464926199766448065149132578842896299622601110294217590999975878959038464000000000000000000000 : Int) = (17242168160843461459802445602226477562881945437458488425733846747381591637560029258210858560488966857032841117789041975299376997048946379369735620575149422749539079391096601 : Int) * 156737250331854771203421941447827306262782033115403876222597184701509674626235062969184548463030463618168429927688302730685818278695047003907072553527164272640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P03LogY) * q11EdgeS001G002082P03LogP6) / ((1 : Rat) - (q11EdgeS001G002082P03LogY ^ 2))))) + ((q11EdgeS001G002082P03LogK : Rat) * L2.lo)) = N3.frac (17242168160843461459802445602226477562881945437458488425733846747381591637560029258210858560488966857032841117789041975299376997048946379369735620575149422749539079391096601) (14947629006562687988607591767103891969946101485767734167346685857916800940154558464926199766448065149132578842896299622601110294217590999975878959038464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (327266538825128695992343854611798529309943859335296975826149091892396875177520264859069861599979391751222758961674445152639102498067865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (407109741121700704424472575189161834448784501598451626552200479744180973055156007712167658345533671735502415396592994105677450074532589620537850788382244864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (52245750110618257067807313815942435420927344371801292074199061567169891542078354323061516154343487872722809975896100910228606092898349001302357517842388090880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76184094844581095847371795923336566658048015754416584817855170137792278730939894614955207606947002737261570663320836542433295572478888 : Int) * 407109741121700704424472575189161834448784501598451626552200479744180973055156007712167658345533671735502415396592994105677450074532589620537850788382244864 + (560172149710664412772480265535975788489764858124718939236998752645553239788086484116895722224316791944582730786693136170285113447165486701574167 : Int) * 327266538825128695992343854611798529309943859335296975826149091892396875177520264859069861599979391751222758961674445152639102498067865) * (52245750110618257067807313815942435420927344371801292074199061567169891542078354323061516154343487872722809975896100910228606092898349001302357517842388090880 : Int) = (-12162243032603235644953119373183930219426918935061999693937311710437119186955371510141282267184014285250909800696371368420806324147881790170807035559808038691 : Int) * 327266538825128695992343854611798529309943859335296975826149091892396875177520264859069861599979391751222758961674445152639102498067865 * 407109741121700704424472575189161834448784501598451626552200479744180973055156007712167658345533671735502415396592994105677450074532589620537850788382244864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P03LogY) * q11EdgeS001G002082P03LogP6) / ((1 : Rat) - (q11EdgeS001G002082P03LogY ^ 2))))) = N3.frac (-12162243032603235644953119373183930219426918935061999693937311710437119186955371510141282267184014285250909800696371368420806324147881790170807035559808038691) (52245750110618257067807313815942435420927344371801292074199061567169891542078354323061516154343487872722809975896100910228606092898349001302357517842388090880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (52245750110618257067807313815942435420927344371801292074199061567169891542078354323061516154343487872722809975896100910228606092898349001302357517842388090880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871165743122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (52245750110618257067807313815942435420927344371801292074199061567169891542078354323061516154343487872722809975896100910228606092898349001302357517842388090880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12162243032603235644953119373183930219426918935061999693937311710437119186955371510141282267184014285250909800696371368420806324147881790170807035559808038691 : Int) * 871165743122 + (1 : Int) * 52245750110618257067807313815942435420927344371801292074199061567169891542078354323061516154343487872722809975896100910228606092898349001302357517842388090880) * (52245750110618257067807313815942435420927344371801292074199061567169891542078354323061516154343487872722809975896100910228606092898349001302357517842388090880 : Int) = (-12162243032543263417483080247326725179557297454139243157470490385226622635219992594730507067954277192790060404564297814596751597349821814775820651202963535651 : Int) * 52245750110618257067807313815942435420927344371801292074199061567169891542078354323061516154343487872722809975896100910228606092898349001302357517842388090880 * 871165743122 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P03LogY) * q11EdgeS001G002082P03LogP6) / ((1 : Rat) - (q11EdgeS001G002082P03LogY ^ 2))))) + ((q11EdgeS001G002082P03LogUp - q11EdgeS001G002082P03LogDown) / q11EdgeS001G002082P03LogDown)) = N3.frac (-12162243032543263417483080247326725179557297454139243157470490385226622635219992594730507067954277192790060404564297814596751597349821814775820651202963535651) (52245750110618257067807313815942435420927344371801292074199061567169891542078354323061516154343487872722809975896100910228606092898349001302357517842388090880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G002082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (52245750110618257067807313815942435420927344371801292074199061567169891542078354323061516154343487872722809975896100910228606092898349001302357517842388090880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4982543002187562662869197255701297323315367161922578055782228619305600313384852821642066588816021716377526280965433207533703431405863666658626319679488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12162243032543263417483080247326725179557297454139243157470490385226622635219992594730507067954277192790060404564297814596751597349821814775820651202963535651 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 52245750110618257067807313815942435420927344371801292074199061567169891542078354323061516154343487872722809975896100910228606092898349001302357517842388090880) * (4982543002187562662869197255701297323315367161922578055782228619305600313384852821642066588816021716377526280965433207533703431405863666658626319679488000000000000000000000 : Int) = (5747389386967251576574290449589806996543992292820159999774456103480618310821846628343240858680231737144289820810547989982905390919896318306625594939874474932607683888214093 : Int) * 52245750110618257067807313815942435420927344371801292074199061567169891542078354323061516154343487872722809975896100910228606092898349001302357517842388090880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P03LogY) * q11EdgeS001G002082P03LogP6) / ((1 : Rat) - (q11EdgeS001G002082P03LogY ^ 2))))) + ((q11EdgeS001G002082P03LogUp - q11EdgeS001G002082P03LogDown) / q11EdgeS001G002082P03LogDown)) + ((q11EdgeS001G002082P03LogK : Rat) * L2.hi)) = N3.frac (5747389386967251576574290449589806996543992292820159999774456103480618310821846628343240858680231737144289820810547989982905390919896318306625594939874474932607683888214093) (4982543002187562662869197255701297323315367161922578055782228619305600313384852821642066588816021716377526280965433207533703431405863666658626319679488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14947629006562687988607591767103891969946101485767734167346685857916800940154558464926199766448065149132578842896299622601110294217590999975878959038464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268292407618 : Int) * 14947629006562687988607591767103891969946101485767734167346685857916800940154558464926199766448065149132578842896299622601110294217590999975878959038464000000000000000000000 ≤ (17242168160843461459802445602226477562881945437458488425733846747381591637560029258210858560488966857032841117789041975299376997048946379369735620575149422749539079391096601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2469423276855837756656677269951274584272485162348798921245556910266302090614798806082263313617165972056467785141444250784948999143932244710950313153726735029118687170789376 rfl
  have hInt115 : (17242168160843461459802445602226477562881945437458488425733846747381591637560029258210858560488966857032841117789041975299376997048946379369735620575149422749539079391096601 : Int) * 1099511627776 < ((1268292407618 : Int)+1) * 14947629006562687988607591767103891969946101485767734167346685857916800940154558464926199766448065149132578842896299622601110294217590999975878959038464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12478205729706850231950914497152617385673616323418935246101128947650498849539759658843936452830899177076111057754855371816161295073658755264928645884737264970881312829210623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P03LogY) * q11EdgeS001G002082P03LogP6) / ((1 : Rat) - (q11EdgeS001G002082P03LogY ^ 2))))) + ((q11EdgeS001G002082P03LogK : Rat) * L2.lo))) = N3.frac (1268292407618) 1099511627776 := root129_rdn_cert (1268292407618 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4982543002187562662869197255701297323315367161922578055782228619305600313384852821642066588816021716377526280965433207533703431405863666658626319679488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268292407623 : Int)-1) * 4982543002187562662869197255701297323315367161922578055782228619305600313384852821642066588816021716377526280965433207533703431405863666658626319679488000000000000000000000 < (5747389386967251576574290449589806996543992292820159999774456103480618310821846628343240858680231737144289820810547989982905390919896318306625594939874474932607683888214093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2257678449732712124866014011247399286588914251509469103100246947767405245357273129616695308124627484684066835518535056275052931705312816610937894007246412335526216013447167 rfl
  have hInt119 : (5747389386967251576574290449589806996543992292820159999774456103480618310821846628343240858680231737144289820810547989982905390919896318306625594939874474932607683888214093 : Int) * 1099511627776 ≤ (1268292407623 : Int) * 4982543002187562662869197255701297323315367161922578055782228619305600313384852821642066588816021716377526280965433207533703431405863666658626319679488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2724864552454850538003183244453898036726452910413108952681981671538195068027579692025371280691394231693459445446898151258650499700550850047688425672241587664473783986552832 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P03LogY) * q11EdgeS001G002082P03LogP6) / ((1 : Rat) - (q11EdgeS001G002082P03LogY ^ 2))))) + ((q11EdgeS001G002082P03LogUp - q11EdgeS001G002082P03LogDown) / q11EdgeS001G002082P03LogDown)) + ((q11EdgeS001G002082P03LogK : Rat) * L2.hi))) = N3.frac (1268292407623) 1099511627776 := root129_rup_cert (1268292407623 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G002082P03LogPositive.lo = N3.frac (634146203809) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G002082P03LogPositive.hi = N3.frac (1268292407623) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268292407618 : Int) * 549755813888 = (634146203809 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P03LogY) * q11EdgeS001G002082P03LogP6) / ((1 : Rat) - (q11EdgeS001G002082P03LogY ^ 2))))) + ((q11EdgeS001G002082P03LogK : Rat) * L2.lo))) = q11EdgeS001G002082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268292407623 : Int) * 1099511627776 = (1268292407623 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G002082P03LogY * q11EdgeS001G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P03LogY) * q11EdgeS001G002082P03LogP6) / ((1 : Rat) - (q11EdgeS001G002082P03LogY ^ 2))))) + ((q11EdgeS001G002082P03LogUp - q11EdgeS001G002082P03LogDown) / q11EdgeS001G002082P03LogDown)) + ((q11EdgeS001G002082P03LogK : Rat) * L2.hi))) = q11EdgeS001G002082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G002082P03LogValue : QI := ⟨((634146203809 : Rat) / 549755813888), ((1268292407623 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082P03LogValue_exact : logI q11EdgeS001G002082P03LogArgument = q11EdgeS001G002082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082P03LogArgument q11EdgeS001G002082P03LogK q11EdgeS001G002082P03LogPositive q11EdgeS001G002082P03LogValue q11EdgeS001G002082P03LogK_exact q11EdgeS001G002082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P03LogArgument = N3.frac (310158792936479980143504794859318136735441) (97864040793271908065352799795662001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97864040793271908065352799795662001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97864040793271908065352799795662001562499 rfl
  have hInt7 : (0 : Int) * 97864040793271908065352799795662001562500 < (310158792936479980143504794859318136735441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310158792936479980143504794859318136735440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P03LogPositive.lo = N3.frac (634146203809) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G002082P03LogPositive.hi = N3.frac (1268292407623) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G002082P03LogValue.lo = N3.frac (634146203809) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G002082P03LogValue.hi = N3.frac (1268292407623) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634146203809 : Int) * 549755813888 = (634146203809 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G002082P03LogPositive.lo = q11EdgeS001G002082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1268292407623 : Int) * 1099511627776 = (1268292407623 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G002082P03LogPositive.hi = q11EdgeS001G002082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082P03AtanMagnitude : Rat := ((556429909874110361271 : Rat) / 23335559431250000000)
def q11EdgeS001G002082P03AtanReduced : Rat := ((23335559431250000000 : Rat) / 556429909874110361271)
def q11EdgeS001G002082P03AtanRatio : Rat := ((23335559431250000000 : Rat) / 556429909874110361271)
def q11EdgeS001G002082P03AtanDown : Rat := ((23055661171 : Rat) / 549755813888)
def q11EdgeS001G002082P03AtanUp : Rat := ((46111322343 : Rat) / 1099511627776)
def q11EdgeS001G002082P03AtanIndex : Nat := 0
theorem q11EdgeS001G002082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082P03AtanArgument = q11EdgeS001G002082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082P03AtanArgument = N3.frac (556429909874110361271) (23335559431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23335559431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23335559431249999999 rfl
  have hInt5 : (0 : Int) * 23335559431250000000 ≤ (556429909874110361271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556429909874110361271 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082P03AtanMagnitude = N3.frac (556429909874110361271) (23335559431250000000) := rfl
  have hInt8 : (23335559431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23335559431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556429909874110361271 : Int) * 23335559431250000000 = (556429909874110361271 : Int) * 23335559431250000000 := rfl
  have hBridge11 : q11EdgeS001G002082P03AtanArgument = q11EdgeS001G002082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082P03AtanMagnitude = q11EdgeS001G002082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G002082P03AtanMagnitude = N3.frac (556429909874110361271) (23335559431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23335559431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23335559431249999999 rfl
  have hInt5 : (1 : Int) * 23335559431250000000 < (556429909874110361271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533094350442860361270 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (23335559431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (556429909874110361271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556429909874110361271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 23335559431250000000 * (556429909874110361271 : Int) = (23335559431250000000 : Int) * 1 * (556429909874110361271 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082P03AtanMagnitude) = N3.frac (23335559431250000000) (556429909874110361271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082P03AtanReduced = N3.frac (23335559431250000000) (556429909874110361271) := rfl
  have hInt14 : (556429909874110361271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (556429909874110361271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (23335559431250000000 : Int) * 556429909874110361271 = (23335559431250000000 : Int) * 556429909874110361271 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082P03AtanMagnitude) = q11EdgeS001G002082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082P03AtanIndex_exact : atIdx q11EdgeS001G002082P03AtanReduced = q11EdgeS001G002082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G002082P03AtanReduced = N3.frac (23335559431250000000) (556429909874110361271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (556429909874110361271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556429909874110361270 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (23335559431250000000 : Int) * 8 < (1 : Int) * 556429909874110361271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369745434424110361270 rfl
  have hBridge13 : q11EdgeS001G002082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G002082P03AtanIndex]
theorem q11EdgeS001G002082P03AtanRatio_exact : (q11EdgeS001G002082P03AtanReduced - (q11EdgeS001G002082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082P03AtanReduced * ((q11EdgeS001G002082P03AtanIndex : Rat) / 4)) = q11EdgeS001G002082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G002082P03AtanReduced = N3.frac (23335559431250000000) (556429909874110361271) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G002082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G002082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G002082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (556429909874110361271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556429909874110361271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((23335559431250000000 : Int) * 1 - (0 : Int) * 556429909874110361271) * (556429909874110361271 : Int) = (23335559431250000000 : Int) * 556429909874110361271 * 1 := rfl
  have hBridge16 : (q11EdgeS001G002082P03AtanReduced - ((q11EdgeS001G002082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (23335559431250000000) (556429909874110361271) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (556429909874110361271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23335559431250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 556429909874110361271 * 1 := rfl
  have hBridge22 : (q11EdgeS001G002082P03AtanReduced * ((q11EdgeS001G002082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082P03AtanReduced * ((q11EdgeS001G002082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (556429909874110361271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556429909874110361271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23335559431250000000 : Int) * 1 * (556429909874110361271 : Int) = (23335559431250000000 : Int) * 556429909874110361271 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P03AtanReduced - ((q11EdgeS001G002082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P03AtanReduced * ((q11EdgeS001G002082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23335559431250000000) (556429909874110361271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082P03AtanRatio = N3.frac (23335559431250000000) (556429909874110361271) := rfl
  have hInt35 : (556429909874110361271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (556429909874110361271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23335559431250000000 : Int) * 556429909874110361271 = (23335559431250000000 : Int) * 556429909874110361271 := rfl
  have hBridge38 : ((q11EdgeS001G002082P03AtanReduced - ((q11EdgeS001G002082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P03AtanReduced * ((q11EdgeS001G002082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082P03AtanDown_exact : rdn q11EdgeS001G002082P03AtanRatio = q11EdgeS001G002082P03AtanDown := by
  have hBridge1 : q11EdgeS001G002082P03AtanRatio = N3.frac (23335559431250000000) (556429909874110361271) := rfl
  have hInt2 : 0 < (556429909874110361271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46111322342 : Int) * 556429909874110361271 ≤ (23335559431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 382164753350846183318 rfl
  have hInt4 : (23335559431250000000 : Int) * 1099511627776 < ((46111322342 : Int)+1) * 556429909874110361271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174265156523264177952 rfl
  have hBridge5 : (rdn q11EdgeS001G002082P03AtanRatio) = N3.frac (46111322342) 1099511627776 := root129_rdn_cert (46111322342 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P03AtanDown = N3.frac (23055661171) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46111322342 : Int) * 549755813888 = (23055661171 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082P03AtanRatio) = q11EdgeS001G002082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082P03AtanUp_exact : rup q11EdgeS001G002082P03AtanRatio = q11EdgeS001G002082P03AtanUp := by
  have hBridge1 : q11EdgeS001G002082P03AtanRatio = N3.frac (23335559431250000000) (556429909874110361271) := rfl
  have hInt2 : 0 < (556429909874110361271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46111322343 : Int)-1) * 556429909874110361271 < (23335559431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382164753350846183317 rfl
  have hInt4 : (23335559431250000000 : Int) * 1099511627776 ≤ (46111322343 : Int) * 556429909874110361271 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174265156523264177953 rfl
  have hBridge5 : (rup q11EdgeS001G002082P03AtanRatio) = N3.frac (46111322343) 1099511627776 := root129_rup_cert (46111322343 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P03AtanUp = N3.frac (46111322343) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46111322343 : Int) * 1099511627776 = (46111322343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082P03AtanRatio) = q11EdgeS001G002082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082P03AtanH0 : Rat := ((8732671630076941836335256717968039690518092422283192590240910047078077929960261674232898361620089094544908942054494301357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G002082P03AtanH1 : Rat := ((9626815836054278962078428644268005688862590225660135208735851920421810078775621639047935865289883 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G002082P03AtanH2 : Rat := ((19107638950214380339001913481882302396569439153037573694949906785502893917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G002082P03AtanH3 : Rat := ((9030688730801939260470996379969398330444699139759 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G002082P03AtanH4 : Rat := ((3319761932331942616620815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G002082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P03AtanP1 : Rat := ((531563512031957091241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G002082P03AtanP2 : Rat := ((282559767323748591307762052464585598920081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G002082P03AtanP3 : Rat := ((150198462277544430466007433586970748008709854590415659584110521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G002082P03AtanP4 : Rat := ((79840022110050942157812092045430507956899888998003029434168003856354368033425046561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G002082P03AtanP5 : Rat := ((42440042553527784183569809185431518807942562688092277560877671806335386890548307535601740182684550272201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G002082P03AtanP6 : Rat := ((22559578070538937262351430493360734458275797051265119671649656165999486795373331199988813589252673797688145711281778742891441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G002082P03AtanH6_exact : hsum (-q11EdgeS001G002082P03AtanDown ^ 2) 6 0 = q11EdgeS001G002082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G002082P03AtanDown = N3.frac (23055661171) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23055661171 : Int) * (23055661171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531563512031957091241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P03AtanDown ^ 2) = (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) := pow_two q11EdgeS001G002082P03AtanDown
  have hBridge8 : (q11EdgeS001G002082P03AtanDown ^ 2) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P03AtanDown ^ 2)) = N3.frac (-531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082P03AtanH5_exact : hsum (-q11EdgeS001G002082P03AtanDown ^ 2) 5 1 = q11EdgeS001G002082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G002082P03AtanDown = N3.frac (23055661171) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23055661171 : Int) * (23055661171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531563512031957091241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P03AtanDown ^ 2) = (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) := pow_two q11EdgeS001G002082P03AtanDown
  have hBridge8 : (q11EdgeS001G002082P03AtanDown ^ 2) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P03AtanDown ^ 2)) = N3.frac (-531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-531563512031957091241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH6)) = q11EdgeS001G002082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P03AtanDown ^ 2) 5 0 q11EdgeS001G002082P03AtanH6 q11EdgeS001G002082P03AtanH5 q11EdgeS001G002082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_694db751dd5c8588 : q11EdgeS001G002082P03AtanH4 = N3.frac (3319761932331942616620815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P03AtanH4_exact : hsum (-q11EdgeS001G002082P03AtanDown ^ 2) 4 2 = q11EdgeS001G002082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G002082P03AtanDown = N3.frac (23055661171) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23055661171 : Int) * (23055661171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531563512031957091241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P03AtanDown ^ 2) = (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) := pow_two q11EdgeS001G002082P03AtanDown
  have hBridge8 : (q11EdgeS001G002082P03AtanDown ^ 2) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P03AtanDown ^ 2)) = N3.frac (-531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P03AtanH4 = N3.frac (3319761932331942616620815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_694db751dd5c8588
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-531563512031957091241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-531563512031957091241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH5) = N3.frac (-531563512031957091241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-531563512031957091241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319761932331942616620815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH5)) = N3.frac (3319761932331942616620815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319761932331942616620815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319761932331942616620815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH5)) = q11EdgeS001G002082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P03AtanDown ^ 2) 4 1 q11EdgeS001G002082P03AtanH5 q11EdgeS001G002082P03AtanH4 q11EdgeS001G002082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_768a050f2bb53341 : q11EdgeS001G002082P03AtanH3 = N3.frac (9030688730801939260470996379969398330444699139759) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P03AtanH3_exact : hsum (-q11EdgeS001G002082P03AtanDown ^ 2) 3 3 = q11EdgeS001G002082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G002082P03AtanDown = N3.frac (23055661171) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23055661171 : Int) * (23055661171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531563512031957091241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P03AtanDown ^ 2) = (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) := pow_two q11EdgeS001G002082P03AtanDown
  have hBridge8 : (q11EdgeS001G002082P03AtanDown ^ 2) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P03AtanDown ^ 2)) = N3.frac (-531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P03AtanH3 = N3.frac (9030688730801939260470996379969398330444699139759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_768a050f2bb53341
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P03AtanH4 = N3.frac (3319761932331942616620815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_694db751dd5c8588
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-531563512031957091241 : Int) * (3319761932331942616620815 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1764664311860363702043360351800407668054781415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH4) = N3.frac (-1764664311860363702043360351800407668054781415) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1764664311860363702043360351800407668054781415 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9030688730801939260470996379969398330444699139759 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH4)) = N3.frac (9030688730801939260470996379969398330444699139759) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9030688730801939260470996379969398330444699139759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9030688730801939260470996379969398330444699139759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH4)) = q11EdgeS001G002082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P03AtanDown ^ 2) 3 2 q11EdgeS001G002082P03AtanH4 q11EdgeS001G002082P03AtanH3 q11EdgeS001G002082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c2cfd833e89ed873 : q11EdgeS001G002082P03AtanH2 = N3.frac (19107638950214380339001913481882302396569439153037573694949906785502893917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P03AtanH2_exact : hsum (-q11EdgeS001G002082P03AtanDown ^ 2) 2 4 = q11EdgeS001G002082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G002082P03AtanDown = N3.frac (23055661171) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23055661171 : Int) * (23055661171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531563512031957091241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P03AtanDown ^ 2) = (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) := pow_two q11EdgeS001G002082P03AtanDown
  have hBridge8 : (q11EdgeS001G002082P03AtanDown ^ 2) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P03AtanDown ^ 2)) = N3.frac (-531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P03AtanH2 = N3.frac (19107638950214380339001913481882302396569439153037573694949906785502893917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c2cfd833e89ed873
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P03AtanH3 = N3.frac (9030688730801939260470996379969398330444699139759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_768a050f2bb53341
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-531563512031957091241 : Int) * (9030688730801939260470996379969398330444699139759 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4800384617812495953445953669922431525006983563747567192122072573750919 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH3) = N3.frac (-4800384617812495953445953669922431525006983563747567192122072573750919) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4800384617812495953445953669922431525006983563747567192122072573750919 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19107638950214380339001913481882302396569439153037573694949906785502893917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH3)) = N3.frac (19107638950214380339001913481882302396569439153037573694949906785502893917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19107638950214380339001913481882302396569439153037573694949906785502893917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19107638950214380339001913481882302396569439153037573694949906785502893917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH3)) = q11EdgeS001G002082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P03AtanDown ^ 2) 2 3 q11EdgeS001G002082P03AtanH3 q11EdgeS001G002082P03AtanH2 q11EdgeS001G002082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_07bd8de49719218c : q11EdgeS001G002082P03AtanH1 = N3.frac (9626815836054278962078428644268005688862590225660135208735851920421810078775621639047935865289883) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P03AtanH1_exact : hsum (-q11EdgeS001G002082P03AtanDown ^ 2) 1 5 = q11EdgeS001G002082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G002082P03AtanDown = N3.frac (23055661171) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23055661171 : Int) * (23055661171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531563512031957091241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P03AtanDown ^ 2) = (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) := pow_two q11EdgeS001G002082P03AtanDown
  have hBridge8 : (q11EdgeS001G002082P03AtanDown ^ 2) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P03AtanDown ^ 2)) = N3.frac (-531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P03AtanH1 = N3.frac (9626815836054278962078428644268005688862590225660135208735851920421810078775621639047935865289883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07bd8de49719218c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P03AtanH2 = N3.frac (19107638950214380339001913481882302396569439153037573694949906785502893917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c2cfd833e89ed873
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-531563512031957091241 : Int) * (19107638950214380339001913481882302396569439153037573694949906785502893917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-10156923667014573727235694114153265692580568566169280673652208619845324648752717500975112880997 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH2) = N3.frac (-10156923667014573727235694114153265692580568566169280673652208619845324648752717500975112880997) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-10156923667014573727235694114153265692580568566169280673652208619845324648752717500975112880997 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9626815836054278962078428644268005688862590225660135208735851920421810078775621639047935865289883 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH2)) = N3.frac (9626815836054278962078428644268005688862590225660135208735851920421810078775621639047935865289883) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9626815836054278962078428644268005688862590225660135208735851920421810078775621639047935865289883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9626815836054278962078428644268005688862590225660135208735851920421810078775621639047935865289883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH2)) = q11EdgeS001G002082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P03AtanDown ^ 2) 1 4 q11EdgeS001G002082P03AtanH2 q11EdgeS001G002082P03AtanH1 q11EdgeS001G002082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2cca530f63e4c3df : q11EdgeS001G002082P03AtanH0 = N3.frac (8732671630076941836335256717968039690518092422283192590240910047078077929960261674232898361620089094544908942054494301357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P03AtanH0_exact : hsum (-q11EdgeS001G002082P03AtanDown ^ 2) 0 6 = q11EdgeS001G002082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G002082P03AtanDown = N3.frac (23055661171) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23055661171 : Int) * (23055661171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531563512031957091241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P03AtanDown ^ 2) = (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) := pow_two q11EdgeS001G002082P03AtanDown
  have hBridge8 : (q11EdgeS001G002082P03AtanDown ^ 2) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P03AtanDown ^ 2)) = N3.frac (-531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P03AtanH0 = N3.frac (8732671630076941836335256717968039690518092422283192590240910047078077929960261674232898361620089094544908942054494301357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2cca530f63e4c3df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P03AtanH1 = N3.frac (9626815836054278962078428644268005688862590225660135208735851920421810078775621639047935865289883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07bd8de49719218c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-531563512031957091241 : Int) * (9626815836054278962078428644268005688862590225660135208735851920421810078775621639047935865289883 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-5117264035497873779743214639808106896390558335224862843303498247453330086959750954329323063189797960368881075945214803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH1) = N3.frac (-5117264035497873779743214639808106896390558335224862843303498247453330086959750954329323063189797960368881075945214803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-5117264035497873779743214639808106896390558335224862843303498247453330086959750954329323063189797960368881075945214803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8732671630076941836335256717968039690518092422283192590240910047078077929960261674232898361620089094544908942054494301357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH1)) = N3.frac (8732671630076941836335256717968039690518092422283192590240910047078077929960261674232898361620089094544908942054494301357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8732671630076941836335256717968039690518092422283192590240910047078077929960261674232898361620089094544908942054494301357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8732671630076941836335256717968039690518092422283192590240910047078077929960261674232898361620089094544908942054494301357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P03AtanDown ^ 2)) * q11EdgeS001G002082P03AtanH1)) = q11EdgeS001G002082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P03AtanDown ^ 2) 0 5 q11EdgeS001G002082P03AtanH1 q11EdgeS001G002082P03AtanH0 q11EdgeS001G002082P03AtanH1_exact hBridge33
theorem q11EdgeS001G002082P03AtanP0_exact : (q11EdgeS001G002082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G002082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_465f4bce2450af06 : q11EdgeS001G002082P03AtanP1 = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P03AtanP1_exact : (q11EdgeS001G002082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G002082P03AtanP1 = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_465f4bce2450af06
  have hBridge2 : q11EdgeS001G002082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P03AtanDown = N3.frac (23055661171) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23055661171 : Int) * (23055661171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531563512031957091241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P03AtanDown ^ 2) = (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) := pow_two q11EdgeS001G002082P03AtanDown
  have hBridge10 : (q11EdgeS001G002082P03AtanDown ^ 2) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (531563512031957091241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531563512031957091241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P03AtanP0 * (q11EdgeS001G002082P03AtanDown ^ 2)) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (531563512031957091241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (531563512031957091241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P03AtanP0 * (q11EdgeS001G002082P03AtanDown ^ 2)) = q11EdgeS001G002082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P03AtanDown ^ 2) 0 q11EdgeS001G002082P03AtanP0 q11EdgeS001G002082P03AtanP1 q11EdgeS001G002082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1a1915b3410b4e12 : q11EdgeS001G002082P03AtanP2 = N3.frac (282559767323748591307762052464585598920081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P03AtanP2_exact : (q11EdgeS001G002082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G002082P03AtanP2 = N3.frac (282559767323748591307762052464585598920081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a1915b3410b4e12
  have hBridge2 : q11EdgeS001G002082P03AtanP1 = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_465f4bce2450af06
  have hBridge3 : q11EdgeS001G002082P03AtanDown = N3.frac (23055661171) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23055661171 : Int) * (23055661171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531563512031957091241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P03AtanDown ^ 2) = (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) := pow_two q11EdgeS001G002082P03AtanDown
  have hBridge10 : (q11EdgeS001G002082P03AtanDown ^ 2) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (531563512031957091241 : Int) * (531563512031957091241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (282559767323748591307762052464585598920081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P03AtanP1 * (q11EdgeS001G002082P03AtanDown ^ 2)) = N3.frac (282559767323748591307762052464585598920081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (282559767323748591307762052464585598920081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (282559767323748591307762052464585598920081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P03AtanP1 * (q11EdgeS001G002082P03AtanDown ^ 2)) = q11EdgeS001G002082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P03AtanDown ^ 2) 1 q11EdgeS001G002082P03AtanP1 q11EdgeS001G002082P03AtanP2 q11EdgeS001G002082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1841f5c98545f01c : q11EdgeS001G002082P03AtanP3 = N3.frac (150198462277544430466007433586970748008709854590415659584110521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P03AtanP3_exact : (q11EdgeS001G002082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G002082P03AtanP3 = N3.frac (150198462277544430466007433586970748008709854590415659584110521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1841f5c98545f01c
  have hBridge2 : q11EdgeS001G002082P03AtanP2 = N3.frac (282559767323748591307762052464585598920081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a1915b3410b4e12
  have hBridge3 : q11EdgeS001G002082P03AtanDown = N3.frac (23055661171) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23055661171 : Int) * (23055661171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531563512031957091241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P03AtanDown ^ 2) = (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) := pow_two q11EdgeS001G002082P03AtanDown
  have hBridge10 : (q11EdgeS001G002082P03AtanDown ^ 2) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (282559767323748591307762052464585598920081 : Int) * (531563512031957091241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (150198462277544430466007433586970748008709854590415659584110521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P03AtanP2 * (q11EdgeS001G002082P03AtanDown ^ 2)) = N3.frac (150198462277544430466007433586970748008709854590415659584110521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150198462277544430466007433586970748008709854590415659584110521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (150198462277544430466007433586970748008709854590415659584110521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P03AtanP2 * (q11EdgeS001G002082P03AtanDown ^ 2)) = q11EdgeS001G002082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P03AtanDown ^ 2) 2 q11EdgeS001G002082P03AtanP2 q11EdgeS001G002082P03AtanP3 q11EdgeS001G002082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_417b50b430dcbf86 : q11EdgeS001G002082P03AtanP4 = N3.frac (79840022110050942157812092045430507956899888998003029434168003856354368033425046561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P03AtanP4_exact : (q11EdgeS001G002082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G002082P03AtanP4 = N3.frac (79840022110050942157812092045430507956899888998003029434168003856354368033425046561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_417b50b430dcbf86
  have hBridge2 : q11EdgeS001G002082P03AtanP3 = N3.frac (150198462277544430466007433586970748008709854590415659584110521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1841f5c98545f01c
  have hBridge3 : q11EdgeS001G002082P03AtanDown = N3.frac (23055661171) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23055661171 : Int) * (23055661171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531563512031957091241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P03AtanDown ^ 2) = (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) := pow_two q11EdgeS001G002082P03AtanDown
  have hBridge10 : (q11EdgeS001G002082P03AtanDown ^ 2) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150198462277544430466007433586970748008709854590415659584110521 : Int) * (531563512031957091241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (79840022110050942157812092045430507956899888998003029434168003856354368033425046561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P03AtanP3 * (q11EdgeS001G002082P03AtanDown ^ 2)) = N3.frac (79840022110050942157812092045430507956899888998003029434168003856354368033425046561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79840022110050942157812092045430507956899888998003029434168003856354368033425046561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (79840022110050942157812092045430507956899888998003029434168003856354368033425046561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P03AtanP3 * (q11EdgeS001G002082P03AtanDown ^ 2)) = q11EdgeS001G002082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P03AtanDown ^ 2) 3 q11EdgeS001G002082P03AtanP3 q11EdgeS001G002082P03AtanP4 q11EdgeS001G002082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d00098c6d73de7c8 : q11EdgeS001G002082P03AtanP5 = N3.frac (42440042553527784183569809185431518807942562688092277560877671806335386890548307535601740182684550272201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P03AtanP5_exact : (q11EdgeS001G002082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G002082P03AtanP5 = N3.frac (42440042553527784183569809185431518807942562688092277560877671806335386890548307535601740182684550272201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d00098c6d73de7c8
  have hBridge2 : q11EdgeS001G002082P03AtanP4 = N3.frac (79840022110050942157812092045430507956899888998003029434168003856354368033425046561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_417b50b430dcbf86
  have hBridge3 : q11EdgeS001G002082P03AtanDown = N3.frac (23055661171) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23055661171 : Int) * (23055661171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531563512031957091241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P03AtanDown ^ 2) = (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) := pow_two q11EdgeS001G002082P03AtanDown
  have hBridge10 : (q11EdgeS001G002082P03AtanDown ^ 2) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79840022110050942157812092045430507956899888998003029434168003856354368033425046561 : Int) * (531563512031957091241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (42440042553527784183569809185431518807942562688092277560877671806335386890548307535601740182684550272201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P03AtanP4 * (q11EdgeS001G002082P03AtanDown ^ 2)) = N3.frac (42440042553527784183569809185431518807942562688092277560877671806335386890548307535601740182684550272201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42440042553527784183569809185431518807942562688092277560877671806335386890548307535601740182684550272201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (42440042553527784183569809185431518807942562688092277560877671806335386890548307535601740182684550272201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P03AtanP4 * (q11EdgeS001G002082P03AtanDown ^ 2)) = q11EdgeS001G002082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P03AtanDown ^ 2) 4 q11EdgeS001G002082P03AtanP4 q11EdgeS001G002082P03AtanP5 q11EdgeS001G002082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a7c5f8509a28d57b : q11EdgeS001G002082P03AtanP6 = N3.frac (22559578070538937262351430493360734458275797051265119671649656165999486795373331199988813589252673797688145711281778742891441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P03AtanP6_exact : (q11EdgeS001G002082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G002082P03AtanP6 = N3.frac (22559578070538937262351430493360734458275797051265119671649656165999486795373331199988813589252673797688145711281778742891441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a7c5f8509a28d57b
  have hBridge2 : q11EdgeS001G002082P03AtanP5 = N3.frac (42440042553527784183569809185431518807942562688092277560877671806335386890548307535601740182684550272201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d00098c6d73de7c8
  have hBridge3 : q11EdgeS001G002082P03AtanDown = N3.frac (23055661171) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23055661171 : Int) * (23055661171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531563512031957091241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P03AtanDown ^ 2) = (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanDown) := pow_two q11EdgeS001G002082P03AtanDown
  have hBridge10 : (q11EdgeS001G002082P03AtanDown ^ 2) = N3.frac (531563512031957091241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42440042553527784183569809185431518807942562688092277560877671806335386890548307535601740182684550272201 : Int) * (531563512031957091241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (22559578070538937262351430493360734458275797051265119671649656165999486795373331199988813589252673797688145711281778742891441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P03AtanP5 * (q11EdgeS001G002082P03AtanDown ^ 2)) = N3.frac (22559578070538937262351430493360734458275797051265119671649656165999486795373331199988813589252673797688145711281778742891441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22559578070538937262351430493360734458275797051265119671649656165999486795373331199988813589252673797688145711281778742891441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (22559578070538937262351430493360734458275797051265119671649656165999486795373331199988813589252673797688145711281778742891441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P03AtanP5 * (q11EdgeS001G002082P03AtanDown ^ 2)) = q11EdgeS001G002082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P03AtanDown ^ 2) 5 q11EdgeS001G002082P03AtanP5 q11EdgeS001G002082P03AtanP6 q11EdgeS001G002082P03AtanP5_exact hBridge19
def q11EdgeS001G002082P03AtanSeries : QI := ⟨((791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269 : Rat) / (45045 * 2 ^ 507)), ((791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G002082P03AtanShifted : QI := ⟨((791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269 : Rat) / (45045 * 2 ^ 507)), ((791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G002082P03AtanPositive : QI := ⟨((550374994442968287726627025608609661423344282893659600213189549942636492727742055460268695238719911682272660070433376586098042686003419213328862450137630486386503167288721 : Rat) / (859165191650390625 * 2 ^ 507)), ((550374994443295692300535775377773447565388245698606839900359940339090352784793765007650416972990196427791489241728027698830218658971441042445154359292378655508355993524847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G002082P03AtanValue : QI := ⟨((1681024508815 : Rat) / 1099511627776), ((1681024508817 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0afa36c89a1d1a05 : q11EdgeS001G002082P03AtanSeries.lo = N3.frac (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30cca3d569be910c : q11EdgeS001G002082P03AtanSeries.hi = N3.frac (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P03AtanSeries_exact : atser q11EdgeS001G002082P03AtanRatio = q11EdgeS001G002082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082P03AtanRatio q11EdgeS001G002082P03AtanDown q11EdgeS001G002082P03AtanUp q11EdgeS001G002082P03AtanH0 q11EdgeS001G002082P03AtanP6 q11EdgeS001G002082P03AtanSeries
    q11EdgeS001G002082P03AtanDown_exact q11EdgeS001G002082P03AtanUp_exact q11EdgeS001G002082P03AtanH0_exact q11EdgeS001G002082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P03AtanDown = N3.frac (23055661171) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G002082P03AtanUp = N3.frac (46111322343) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G002082P03AtanH0 = N3.frac (8732671630076941836335256717968039690518092422283192590240910047078077929960261674232898361620089094544908942054494301357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2cca530f63e4c3df
  have hBridge7 : q11EdgeS001G002082P03AtanP6 = N3.frac (22559578070538937262351430493360734458275797051265119671649656165999486795373331199988813589252673797688145711281778742891441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a7c5f8509a28d57b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (23055661171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23055661171 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G002082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23055661171 : Int) * (8732671630076941836335256717968039690518092422283192590240910047078077929960261674232898361620089094544908942054494301357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (201337518220658223638420215250772630711664840333423938568732263308121823335096862655610885966793804790659605011056493229837357509047 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanH0) = N3.frac (201337518220658223638420215250772630711664840333423938568732263308121823335096862655610885966793804790659605011056493229837357509047) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23055661171 : Int) * (22559578070538937262351430493360734458275797051265119671649656165999486795373331199988813589252673797688145711281778742891441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (520125988155067674883200916182082458745711013683929516040321247181935098114016134596504925104090014185287690642589482802295388531937411 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanP6) = N3.frac (520125988155067674883200916182082458745711013683929516040321247181935098114016134596504925104090014185287690642589482802295388531937411) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (520125988155067674883200916182082458745711013683929516040321247181935098114016134596504925104090014185287690642589482802295388531937411 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (520125988155067674883200916182082458745711013683929516040321247181935098114016134596504925104090014185287690642589482802295388531937411 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanP6) / (13 : Rat)) = N3.frac (520125988155067674883200916182082458745711013683929516040321247181935098114016134596504925104090014185287690642589482802295388531937411) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((201337518220658223638420215250772630711664840333423938568732263308121823335096862655610885966793804790659605011056493229837357509047 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (520125988155067674883200916182082458745711013683929516040321247181935098114016134596504925104090014185287690642589482802295388531937411 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanH0) - ((q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanP6) / (13 : Rat))) = N3.frac (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((201337518220658223638420215250772630711664840333423938568732263308121823335096862655610885966793804790659605011056493229837357509047 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (520125988155067674883200916182082458745711013683929516040321247181935098114016134596504925104090014185287690642589482802295388531937411 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (791056903760774881577910804613036778836265338023482635875570593137447521635504921669293483582270293991149853929530366298378805953496913589961884231995145499 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanH0) + ((q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanP6) / (13 : Rat))) = N3.frac (791056903760774881577910804613036778836265338023482635875570593137447521635504921669293483582270293991149853929530366298378805953496913589961884231995145499) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46111322343 : Int) * 549755813888 - (23055661171 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G002082P03AtanUp - q11EdgeS001G002082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((791056903760774881577910804613036778836265338023482635875570593137447521635504921669293483582270293991149853929530366298378805953496913589961884231995145499 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanH0) + ((q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P03AtanUp - q11EdgeS001G002082P03AtanDown)) = N3.frac (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G002082P03AtanSeries.lo = N3.frac (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0afa36c89a1d1a05
  have hBridge52 : q11EdgeS001G002082P03AtanSeries.hi = N3.frac (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30cca3d569be910c
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanH0) - ((q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanP6) / (13 : Rat))) = q11EdgeS001G002082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanH0) + ((q11EdgeS001G002082P03AtanDown * q11EdgeS001G002082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P03AtanUp - q11EdgeS001G002082P03AtanDown)) = q11EdgeS001G002082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b3239a276d5712e9 : q11EdgeS001G002082P03AtanShifted.lo = N3.frac (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_145515c8f10457fe : q11EdgeS001G002082P03AtanShifted.hi = N3.frac (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P03AtanShifted_exact : atanS q11EdgeS001G002082P03AtanReduced = q11EdgeS001G002082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082P03AtanReduced q11EdgeS001G002082P03AtanRatio q11EdgeS001G002082P03AtanIndex q11EdgeS001G002082P03AtanSeries q11EdgeS001G002082P03AtanShifted
    q11EdgeS001G002082P03AtanIndex_exact q11EdgeS001G002082P03AtanRatio_exact q11EdgeS001G002082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P03AtanSeries.lo = N3.frac (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0afa36c89a1d1a05
  have hBridge5 : q11EdgeS001G002082P03AtanSeries.hi = N3.frac (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30cca3d569be910c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G002082P03AtanSeries.lo) = N3.frac (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G002082P03AtanSeries.hi) = N3.frac (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G002082P03AtanShifted.lo = N3.frac (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3239a276d5712e9
  have hBridge17 : q11EdgeS001G002082P03AtanShifted.hi = N3.frac (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_145515c8f10457fe
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G002082P03AtanSeries.lo) = q11EdgeS001G002082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G002082P03AtanSeries.hi) = q11EdgeS001G002082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G002082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b73ed4b5af72c7f5 : q11EdgeS001G002082P03AtanPositive.lo = N3.frac (550374994442968287726627025608609661423344282893659600213189549942636492727742055460268695238719911682272660070433376586098042686003419213328862450137630486386503167288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d36e71548f32883e : q11EdgeS001G002082P03AtanPositive.hi = N3.frac (550374994443295692300535775377773447565388245698606839900359940339090352784793765007650416972990196427791489241728027698830218658971441042445154359292378655508355993524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P03AtanPositive_exact : atanP q11EdgeS001G002082P03AtanMagnitude = q11EdgeS001G002082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082P03AtanMagnitude q11EdgeS001G002082P03AtanReduced q11EdgeS001G002082P03AtanShifted q11EdgeS001G002082P03AtanPositive
    q11EdgeS001G002082P03AtanReduced_exact q11EdgeS001G002082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P03AtanMagnitude = N3.frac (556429909874110361271) (23335559431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23335559431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23335559431249999999 rfl
  have hInt7 : (1 : Int) * 23335559431250000000 < (556429909874110361271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533094350442860361270 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082P03AtanShifted.lo = N3.frac (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3239a276d5712e9
  have hBridge24 : q11EdgeS001G002082P03AtanShifted.hi = N3.frac (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_145515c8f10457fe
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (791056903777940306803616843439035808037441262857765546439089102108449807432175438023680244124057304295409496976514546487876335412521016869316564506851327259 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (550374994442968287726627025608609661423344282893659600213189549942636492727742055460268695238719911682272660070433376586098042686003419213328862450137630486386503167288721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P03AtanShifted.hi) = N3.frac (550374994442968287726627025608609661423344282893659600213189549942636492727742055460268695238719911682272660070433376586098042686003419213328862450137630486386503167288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (791056903760774877973437706698417791895682988881651196767793268307815975476078678698483253652138481237370722958186567994335109800351797770054841705668887269 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (550374994443295692300535775377773447565388245698606839900359940339090352784793765007650416972990196427791489241728027698830218658971441042445154359292378655508355993524847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P03AtanShifted.lo) = N3.frac (550374994443295692300535775377773447565388245698606839900359940339090352784793765007650416972990196427791489241728027698830218658971441042445154359292378655508355993524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082P03AtanPositive.lo = N3.frac (550374994442968287726627025608609661423344282893659600213189549942636492727742055460268695238719911682272660070433376586098042686003419213328862450137630486386503167288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b73ed4b5af72c7f5
  have hBridge46 : q11EdgeS001G002082P03AtanPositive.hi = N3.frac (550374994443295692300535775377773447565388245698606839900359940339090352784793765007650416972990196427791489241728027698830218658971441042445154359292378655508355993524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d36e71548f32883e
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (550374994442968287726627025608609661423344282893659600213189549942636492727742055460268695238719911682272660070433376586098042686003419213328862450137630486386503167288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (550374994442968287726627025608609661423344282893659600213189549942636492727742055460268695238719911682272660070433376586098042686003419213328862450137630486386503167288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P03AtanShifted.hi) = q11EdgeS001G002082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (550374994443295692300535775377773447565388245698606839900359940339090352784793765007650416972990196427791489241728027698830218658971441042445154359292378655508355993524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (550374994443295692300535775377773447565388245698606839900359940339090352784793765007650416972990196427791489241728027698830218658971441042445154359292378655508355993524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P03AtanShifted.lo) = q11EdgeS001G002082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082P03AtanValue_exact : atanI q11EdgeS001G002082P03AtanArgument = q11EdgeS001G002082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082P03AtanArgument q11EdgeS001G002082P03AtanMagnitude q11EdgeS001G002082P03AtanPositive q11EdgeS001G002082P03AtanValue
    q11EdgeS001G002082P03AtanMagnitude_exact q11EdgeS001G002082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P03AtanArgument = N3.frac (556429909874110361271) (23335559431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23335559431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23335559431249999999 rfl
  have hInt7 : (0 : Int) * 23335559431250000000 ≤ (556429909874110361271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556429909874110361271 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P03AtanPositive.lo = N3.frac (550374994442968287726627025608609661423344282893659600213189549942636492727742055460268695238719911682272660070433376586098042686003419213328862450137630486386503167288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b73ed4b5af72c7f5
  have hBridge10 : q11EdgeS001G002082P03AtanPositive.hi = N3.frac (550374994443295692300535775377773447565388245698606839900359940339090352784793765007650416972990196427791489241728027698830218658971441042445154359292378655508355993524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d36e71548f32883e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1681024508815 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (550374994442968287726627025608609661423344282893659600213189549942636492727742055460268695238719911682272660070433376586098042686003419213328862450137630486386503167288721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 175979039449587345629083900385799410817675748011854349041809393426137182766169375194760616581013075136596333721942511119843743032549064162171144784538705742201263275114496 rfl
  have hInt13 : (550374994442968287726627025608609661423344282893659600213189549942636492727742055460268695238719911682272660070433376586098042686003419213328862450137630486386503167288721 : Int) * 1099511627776 < ((1681024508815 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 184006018979811361731131260487245520362984996529185332213744463204454484370179661242536505754974114216093340805708717880669419372503200315580768118936494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G002082P03AtanPositive.lo) = N3.frac (1681024508815) 1099511627776 := root129_rdn_cert (1681024508815 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1681024508817 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (550374994443295692300535775377773447565388245698606839900359940339090352784793765007650416972990196427791489241728027698830218658971441042445154359292378655508355993524847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 175979117019905795851207490902663175058153297709559636060637186202978907475057401634461998337455669571761637476455764887876835953851828320335107591587647210190240871350271 rfl
  have hInt17 : (550374994443295692300535775377773447565388245698606839900359940339090352784793765007650416972990196427791489241728027698830218658971441042445154359292378655508355993524847 : Int) * 1099511627776 ≤ (1681024508817 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 184005941409492911509007669970381756122507446831480045194916670427612759661291634802835123998531519780928037051195464112636326451200436157416805311887552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G002082P03AtanPositive.hi) = N3.frac (1681024508817) 1099511627776 := root129_rup_cert (1681024508817 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082P03AtanValue.lo = N3.frac (1681024508815) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G002082P03AtanValue.hi = N3.frac (1681024508817) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681024508815 : Int) * 1099511627776 = (1681024508815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082P03AtanPositive.lo) = q11EdgeS001G002082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681024508817 : Int) * 1099511627776 = (1681024508817 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082P03AtanPositive.hi) = q11EdgeS001G002082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082P03 : EV := ⟨⟨((-175585770387 : Rat) / 274877906944), ((-351171540771 : Rat) / 549755813888)⟩, ⟨((634146203809 : Rat) / 1099511627776), ((1268292407623 : Rat) / 2199023255552)⟩, ⟨((1681024508815 : Rat) / 1099511627776), ((1681024508817 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G002082P03AtU_exact : edge q11EdgeS001G002082P03U q11EdgeS001G002082Y = q11EdgeS001G002082P03 := by
  refine q11Edge082_exact q11EdgeS001G002082P03U q11EdgeS001G002082Y q11EdgeS001G002082P03LogArgument q11EdgeS001G002082P03AtanArgument q11EdgeS001G002082P03LogValue q11EdgeS001G002082P03AtanValue q11EdgeS001G002082P03
    q11EdgeS001G002082P03LogArgument_exact q11EdgeS001G002082P03AtanArgument_exact q11EdgeS001G002082P03LogValue_exact q11EdgeS001G002082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P03U = N3.frac (556429909874110361271) (312832288604088801250) := rfl
  have hBridge5 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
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
  have hInt17 : 0 < (312832288604088801250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312832288604088801249 rfl
  have hInt18 : (0 : Int) * 312832288604088801250 ≤ (556429909874110361271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556429909874110361271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082P03LogValue.lo = N3.frac (634146203809) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G002082P03LogValue.hi = N3.frac (1268292407623) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634146203809 : Int) * (1099511627776 : Int) = (634146203809 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P03LogValue.lo) = N3.frac (634146203809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1268292407623 : Int) * (2199023255552 : Int) = (1268292407623 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P03LogValue.hi) = N3.frac (1268292407623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082P03AtanValue.lo = N3.frac (1681024508815) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G002082P03AtanValue.hi = N3.frac (1681024508817) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634146203809 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-465365423967 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P03LogValue.lo) - (1 : Rat)) = N3.frac (-465365423967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312832288604088801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343962738863973092671640043520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (556429909874110361271 : Int) * (-465365423967 : Int) * (343962738863973092671640043520000 : Int) = (-258943240916484967869826451982057 : Int) * 312832288604088801250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P03LogValue.lo) - (1 : Rat))) = N3.frac (-258943240916484967869826451982057) (343962738863973092671640043520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (1681024508815 : Int) * (4299534235799663658395500544 : Int) = (490345591635503400143359375 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082P03AtanValue.lo) = N3.frac (490345591635503400143359375) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343962738863973092671640043520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343962738863973092671640043520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-258943240916484967869826451982057 : Int) * 4299534235799663658395500544 + (490345591635503400143359375 : Int) * 343962738863973092671640043520000) * (343962738863973092671640043520000 : Int) = (-219715593585644695858357701982057 : Int) * 343962738863973092671640043520000 * 4299534235799663658395500544 := rfl
  have hBridge57 : ((q11EdgeS001G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P03AtanValue.lo)) = N3.frac (-219715593585644695858357701982057) (343962738863973092671640043520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1268292407623 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-930730847929 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P03LogValue.hi) - (1 : Rat)) = N3.frac (-930730847929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312832288604088801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687925477727946185343280087040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (556429909874110361271 : Int) * (-930730847929 : Int) * (687925477727946185343280087040000 : Int) = (-517886481830187786190282352157759 : Int) * 312832288604088801250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P03LogValue.hi) - (1 : Rat))) = N3.frac (-517886481830187786190282352157759) (687925477727946185343280087040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (1681024508817 : Int) * (4299534235799663658395500544 : Int) = (490345591636086789129140625 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082P03AtanValue.hi) = N3.frac (490345591636086789129140625) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687925477727946185343280087040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687925477727946185343280087040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-517886481830187786190282352157759 : Int) * 4299534235799663658395500544 + (490345591636086789129140625 : Int) * 687925477727946185343280087040000) * (687925477727946185343280087040000 : Int) = (-439431187168413899929619852157759 : Int) * 687925477727946185343280087040000 * 4299534235799663658395500544 := rfl
  have hBridge77 : ((q11EdgeS001G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P03AtanValue.hi)) = N3.frac (-439431187168413899929619852157759) (687925477727946185343280087040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343962738863973092671640043520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-702343081548 : Int) * 343962738863973092671640043520000 ≤ (-219715593585644695858357701982057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290618695952121832511435354144768 rfl
  have hInt80 : (-219715593585644695858357701982057 : Int) * 1099511627776 < ((-702343081548 : Int)+1) * 343962738863973092671640043520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53344042911851260160204689375231 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P03AtanValue.lo))) = N3.frac (-702343081548) 1099511627776 := root129_rdn_cert (-702343081548 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687925477727946185343280087040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-702343081542 : Int)-1) * 687925477727946185343280087040000 < (-439431187168413899929619852157759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303246658750462136160793464406015 rfl
  have hInt84 : (-439431187168413899929619852157759 : Int) * 1099511627776 ≤ (-702343081542 : Int) * 687925477727946185343280087040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384678818977484049182486622633984 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P03AtanValue.hi))) = N3.frac (-702343081542) 1099511627776 := root129_rup_cert (-702343081542 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082P03.g.lo = N3.frac (-175585770387) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-702343081548 : Int) * 274877906944 = (-175585770387 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P03AtanValue.lo))) = q11EdgeS001G002082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082P03.g.hi = N3.frac (-351171540771) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-702343081542 : Int) * 549755813888 = (-351171540771 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P03AtanValue.hi))) = q11EdgeS001G002082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082P03.l.lo = N3.frac (634146203809) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634146203809 : Int) * 1099511627776 = (634146203809 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P03LogValue.lo) = q11EdgeS001G002082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082P03.l.hi = N3.frac (1268292407623) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1268292407623 : Int) * 2199023255552 = (1268292407623 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P03LogValue.hi) = q11EdgeS001G002082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082P03.a.lo = N3.frac (1681024508815) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1681024508815 : Int) * 1099511627776 = (1681024508815 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G002082P03AtanValue.lo = q11EdgeS001G002082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082P03.a.hi = N3.frac (1681024508817) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1681024508817 : Int) * 1099511627776 = (1681024508817 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G002082P03AtanValue.hi = q11EdgeS001G002082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082P03_exact : edge (q11EdgeS001G002082X - pinnedEdge 3) q11EdgeS001G002082Y = q11EdgeS001G002082P03 := by
  rw [q11EdgeS001G002082P03U_exact]
  exact q11EdgeS001G002082P03AtU_exact

end Li2Lean.P0.Q11Data
end
