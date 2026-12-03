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
def q11EdgeS002G001082E2U : Rat := ((1989881170641492998081 : Rat) / 5019588331019675845000)
def q11EdgeS002G001082E2LogArgument : Rat := ((4473242906774969069370469336126949869682561 : Rat) / 25196267012908894844929516528876464025000000)
def q11EdgeS002G001082E2AtanArgument : Rat := ((1989881170641492998081 : Rat) / 716669961350000000000)
theorem q11EdgeS002G001082E2U_exact : q11EdgeS002G001082X - 2 = q11EdgeS002G001082E2U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029057832680844688081 : Int) * 1 - (2 : Int) * 5019588331019675845000) * (5019588331019675845000 : Int) = (1989881170641492998081 : Int) * 5019588331019675845000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082X - (2 : Rat)) = N3.frac (1989881170641492998081) (5019588331019675845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G001082E2U = N3.frac (1989881170641492998081) (5019588331019675845000) := rfl
  have hInt9 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1989881170641492998081 : Int) * 5019588331019675845000 = (1989881170641492998081 : Int) * 5019588331019675845000 := rfl
  have hBridge12 : (q11EdgeS002G001082X - (2 : Rat)) = q11EdgeS002G001082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G001082E2LogArgument_exact : q11EdgeS002G001082E2U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082E2LogArgument := by
  have hBridge1 : q11EdgeS002G001082E2U = N3.frac (1989881170641492998081) (5019588331019675845000) := rfl
  have hInt2 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1989881170641492998081 : Int) * (1989881170641492998081 : Int) * (25196267012908894844929516528876464025000000 : Int) = (3959627073273558575547969336126949869682561 : Int) * 5019588331019675845000 * 5019588331019675845000 := rfl
  have hBridge6 : (q11EdgeS002G001082E2U * q11EdgeS002G001082E2U) = N3.frac (3959627073273558575547969336126949869682561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E2U ^ 2) = (q11EdgeS002G001082E2U * q11EdgeS002G001082E2U) := pow_two q11EdgeS002G001082E2U
  have hBridge8 : (q11EdgeS002G001082E2U ^ 2) = N3.frac (3959627073273558575547969336126949869682561) (25196267012908894844929516528876464025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt10 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143333992270000000 : Int) * (143333992270000000 : Int) * (1007850680516355793797180661155058561 : Int) = (20544633340056419752900000000000000 : Int) * 1003917666203935169 * 1003917666203935169 := rfl
  have hBridge14 : (q11EdgeS002G001082Y * q11EdgeS002G001082Y) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G001082Y ^ 2) = (q11EdgeS002G001082Y * q11EdgeS002G001082Y) := pow_two q11EdgeS002G001082Y
  have hBridge16 : (q11EdgeS002G001082Y ^ 2) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := hBridge15.trans hBridge14
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3959627073273558575547969336126949869682561 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 25196267012908894844929516528876464025000000) * (25196267012908894844929516528876464025000000 : Int) = (4473242906774969069370469336126949869682561 : Int) * 25196267012908894844929516528876464025000000 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082E2U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (4473242906774969069370469336126949869682561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082E2LogArgument = N3.frac (4473242906774969069370469336126949869682561) (25196267012908894844929516528876464025000000) := rfl
  have hInt23 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4473242906774969069370469336126949869682561 : Int) * 25196267012908894844929516528876464025000000 = (4473242906774969069370469336126949869682561 : Int) * 25196267012908894844929516528876464025000000 := rfl
  have hBridge26 : ((q11EdgeS002G001082E2U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082E2AtanArgument_exact : q11EdgeS002G001082E2U / q11EdgeS002G001082Y = q11EdgeS002G001082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G001082E2U = N3.frac (1989881170641492998081) (5019588331019675845000) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1989881170641492998081 : Int) * 1003917666203935169 * (716669961350000000000 : Int) = (1989881170641492998081 : Int) * 5019588331019675845000 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082E2U / q11EdgeS002G001082Y) = N3.frac (1989881170641492998081) (716669961350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082E2AtanArgument = N3.frac (1989881170641492998081) (716669961350000000000) := rfl
  have hInt10 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1989881170641492998081 : Int) * 716669961350000000000 = (1989881170641492998081 : Int) * 716669961350000000000 := rfl
  have hBridge13 : (q11EdgeS002G001082E2U / q11EdgeS002G001082Y) = q11EdgeS002G001082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082E2LogK : Int := -2
def q11EdgeS002G001082E2LogDown : Rat := ((780811314207 : Rat) / 1099511627776)
def q11EdgeS002G001082E2LogUp : Rat := ((24400353569 : Rat) / 34359738368)
def q11EdgeS002G001082E2LogY : Rat := ((-318700313569 : Rat) / 1880322941983)
theorem q11EdgeS002G001082E2LogK_exact : logRed q11EdgeS002G001082E2LogArgument = q11EdgeS002G001082E2LogK := by
  have hBridge1 : q11EdgeS002G001082E2LogArgument = N3.frac (4473242906774969069370469336126949869682561) (25196267012908894844929516528876464025000000) := rfl
  have hInt2 : (25196267012908894844929516528876464025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4475070711219402138000818024953037363615041 : Int) * 4473242906774969069370469336126949869682561 + (-794485877849392211746081908533717622051763 : Int) * 25196267012908894844929516528876464025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082E2LogArgument.num = (4473242906774969069370469336126949869682561 : Int) ∧ q11EdgeS002G001082E2LogArgument.den = (25196267012908894844929516528876464025000000 : Nat) := N3.canonical hInt2 (4475070711219402138000818024953037363615041) (-794485877849392211746081908533717622051763) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4473242906774969069370469336126949869682561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4473242906774969069370469336126949869682561 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4473242906774969069370469336126949869682561 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25196267012908894844929516528876464025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25196267012908894844929516528876464025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25196267012908894844929516528876464025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3149533376613611855616189566109558003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4473242906774969069370469336126949869682561 : Int) * 8 * (3149533376613611855616189566109558003125000 : Int) = (4473242906774969069370469336126949869682561 : Int) * 25196267012908894844929516528876464025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G001082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4473242906774969069370469336126949869682561) (3149533376613611855616189566109558003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3149533376613611855616189566109558003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3149533376613611855616189566109558003124999 rfl
  have hInt42 : (4 : Int) * 3149533376613611855616189566109558003125000 < (4473242906774969069370469336126949869682561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821595213870459785646649743942617596547682 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G001082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G001082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4473242906774969069370469336126949869682561 : Int) - (Nat.log2 25196267012908894844929516528876464025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G001082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G001082E2LogDown_exact : rdn (q11EdgeS002G001082E2LogArgument / pow2z q11EdgeS002G001082E2LogK) = q11EdgeS002G001082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G001082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G001082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G001082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G001082E2LogArgument = N3.frac (4473242906774969069370469336126949869682561) (25196267012908894844929516528876464025000000) := rfl
  have hInt11 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4473242906774969069370469336126949869682561 : Int) * 4 * (6299066753227223711232379132219116006250000 : Int) = (4473242906774969069370469336126949869682561 : Int) * 25196267012908894844929516528876464025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082E2LogArgument / pow2z q11EdgeS002G001082E2LogK) = N3.frac (4473242906774969069370469336126949869682561) (6299066753227223711232379132219116006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6299066753227223711232379132219116006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (780811314207 : Int) * 6299066753227223711232379132219116006250000 ≤ (4473242906774969069370469336126949869682561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 622955538230785550746549468771991716664336 rfl
  have hInt19 : (4473242906774969069370469336126949869682561 : Int) * 1099511627776 < ((780811314207 : Int)+1) * 6299066753227223711232379132219116006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5676111214996438160485829663447124289585663 rfl
  have hBridge20 : (rdn (q11EdgeS002G001082E2LogArgument / pow2z q11EdgeS002G001082E2LogK)) = N3.frac (780811314207) 1099511627776 := root129_rdn_cert (780811314207 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G001082E2LogDown = N3.frac (780811314207) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (780811314207 : Int) * 1099511627776 = (780811314207 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G001082E2LogArgument / pow2z q11EdgeS002G001082E2LogK)) = q11EdgeS002G001082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G001082E2LogUp_exact : rup (q11EdgeS002G001082E2LogArgument / pow2z q11EdgeS002G001082E2LogK) = q11EdgeS002G001082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G001082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G001082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G001082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G001082E2LogArgument = N3.frac (4473242906774969069370469336126949869682561) (25196267012908894844929516528876464025000000) := rfl
  have hInt18 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4473242906774969069370469336126949869682561 : Int) * 4 * (6299066753227223711232379132219116006250000 : Int) = (4473242906774969069370469336126949869682561 : Int) * 25196267012908894844929516528876464025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G001082E2LogArgument / pow2z q11EdgeS002G001082E2LogK) = N3.frac (4473242906774969069370469336126949869682561) (6299066753227223711232379132219116006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6299066753227223711232379132219116006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((780811314208 : Int)-1) * 6299066753227223711232379132219116006250000 < (4473242906774969069370469336126949869682561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 622955538230785550746549468771991716664335 rfl
  have hInt26 : (4473242906774969069370469336126949869682561 : Int) * 1099511627776 ≤ (780811314208 : Int) * 6299066753227223711232379132219116006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5676111214996438160485829663447124289585664 rfl
  have hBridge27 : (rup (q11EdgeS002G001082E2LogArgument / pow2z q11EdgeS002G001082E2LogK)) = N3.frac (780811314208) 1099511627776 := root129_rup_cert (780811314208 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G001082E2LogUp = N3.frac (24400353569) (34359738368) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (780811314208 : Int) * 34359738368 = (24400353569 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G001082E2LogArgument / pow2z q11EdgeS002G001082E2LogK)) = q11EdgeS002G001082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G001082E2LogY_exact : logCoordinate q11EdgeS002G001082E2LogDown = q11EdgeS002G001082E2LogY := by
  have hBridge1 : q11EdgeS002G001082E2LogDown = N3.frac (780811314207) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((780811314207 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-318700313569 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082E2LogDown - (1 : Rat)) = N3.frac (-318700313569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((780811314207 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1880322941983 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082E2LogDown + (1 : Rat)) = N3.frac (1880322941983) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-318700313569 : Int) * 1099511627776 * (1880322941983 : Int) = (-318700313569 : Int) * 1099511627776 * (1880322941983 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082E2LogDown - (1 : Rat)) / (q11EdgeS002G001082E2LogDown + (1 : Rat))) = N3.frac (-318700313569) (1880322941983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082E2LogDown = ((q11EdgeS002G001082E2LogDown - (1 : Rat)) / (q11EdgeS002G001082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082E2LogDown = N3.frac (-318700313569) (1880322941983) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082E2LogY = N3.frac (-318700313569) (1880322941983) := rfl
  have hInt23 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-318700313569 : Int) * 1880322941983 = (-318700313569 : Int) * 1880322941983 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082E2LogDown = q11EdgeS002G001082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082E2LogH0 : Rat := ((175730222048811967617150625599518825768237583855639315867657907709026189683269991947779511972727987317838299819877660287520452 : Rat) / 174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435)
def q11EdgeS002G001082E2LogH1 : Rat := ((16696493036617059447528974371261193141379693103897983149474024687860823276850510832128546575501564297 : Rat) / 49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915)
def q11EdgeS002G001082E2LogH2 : Rat := ((2842865336017270749852101070507583994046345298461843207805397210196782922272 : Rat) / 13922115212528067104070105154035942457735014192223887628248337866592437674235)
def q11EdgeS002G001082E2LogH3 : Rat := ((115077989327438551115420515582915703310549194419885 : Rat) / 787535843604887557966955231334849376327335353669823)
def q11EdgeS002G001082E2LogH4 : Rat := ((3618717003313132595759548 : Rat) / 31820529295328439455750601)
def q11EdgeS002G001082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082E2LogP1 : Rat := ((101569889868978925517761 : Rat) / 3535614366147604383972289)
def q11EdgeS002G001082E2LogP2 : Rat := ((10316442527996507771480877591060419641926453121 : Rat) / 12500568946109326316935797322775386925830719899521)
def q11EdgeS002G001082E2LogP3 : Rat := ((1047839931408255829881089429300192742729873322578841665372957219382081 : Rat) / 44197191150882752711333667155669658595984172038805992470629644020928373569)
def q11EdgeS002G001082E2LogP4 : Rat := ((106428986433454976034375674434015841394886526232498121609808407867132343833806614507410640641 : Rat) / 156264223976432833240948316021246627080866913383017763144230667688628936088065889877310180336029441)
def q11EdgeS002G001082E2LogP5 : Rat := ((10809980430913074077197264991587745297075682495959892523575101788006398578667790326109448455599908420748931633924801 : Rat) / 552490035205982855157728366545521505456371223208159577458771068650893746899860603288326590012932209869587802237377632160449)
def q11EdgeS002G001082E2LogP6 : Rat := ((1097968521853658282392569794237383716198035166449984043811199664814030456331191638170455785684105865032507074307049161898943695531463890561 : Rat) / 1953391705627668703142768969768584355137495582010058977322986158265453049212991989860855249163415030530998212824550161849012900992955692243617797761)
theorem q11EdgeS002G001082E2LogH6_exact : hsum (q11EdgeS002G001082E2LogY ^ 2) 6 0 = q11EdgeS002G001082E2LogH6 := by
  have hBridge1 : q11EdgeS002G001082E2LogY = N3.frac (-318700313569) (1880322941983) := rfl
  have hInt2 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-318700313569 : Int) * (-318700313569 : Int) * (3535614366147604383972289 : Int) = (101569889868978925517761 : Int) * 1880322941983 * 1880322941983 := rfl
  have hBridge6 : (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) = N3.frac (101569889868978925517761) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E2LogY ^ 2) = (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) := pow_two q11EdgeS002G001082E2LogY
  have hBridge8 : (q11EdgeS002G001082E2LogY ^ 2) = N3.frac (101569889868978925517761) (3535614366147604383972289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082E2LogH5_exact : hsum (q11EdgeS002G001082E2LogY ^ 2) 5 1 = q11EdgeS002G001082E2LogH5 := by
  have hBridge1 : q11EdgeS002G001082E2LogY = N3.frac (-318700313569) (1880322941983) := rfl
  have hInt2 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-318700313569 : Int) * (-318700313569 : Int) * (3535614366147604383972289 : Int) = (101569889868978925517761 : Int) * 1880322941983 * 1880322941983 := rfl
  have hBridge6 : (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) = N3.frac (101569889868978925517761) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E2LogY ^ 2) = (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) := pow_two q11EdgeS002G001082E2LogY
  have hBridge8 : (q11EdgeS002G001082E2LogY ^ 2) = N3.frac (101569889868978925517761) (3535614366147604383972289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101569889868978925517761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3535614366147604383972289 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH6)) = q11EdgeS002G001082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082E2LogY ^ 2) 5 0 q11EdgeS002G001082E2LogH6 q11EdgeS002G001082E2LogH5 q11EdgeS002G001082E2LogH6_exact hBridge32
theorem q11EdgeS002G001082E2LogH4_exact : hsum (q11EdgeS002G001082E2LogY ^ 2) 4 2 = q11EdgeS002G001082E2LogH4 := by
  have hBridge1 : q11EdgeS002G001082E2LogY = N3.frac (-318700313569) (1880322941983) := rfl
  have hInt2 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-318700313569 : Int) * (-318700313569 : Int) * (3535614366147604383972289 : Int) = (101569889868978925517761 : Int) * 1880322941983 * 1880322941983 := rfl
  have hBridge6 : (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) = N3.frac (101569889868978925517761) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E2LogY ^ 2) = (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) := pow_two q11EdgeS002G001082E2LogY
  have hBridge8 : (q11EdgeS002G001082E2LogY ^ 2) = N3.frac (101569889868978925517761) (3535614366147604383972289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E2LogH4 = N3.frac (3618717003313132595759548) (31820529295328439455750601) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101569889868978925517761 : Int) * (1 : Int) * (3535614366147604383972289 : Int) = (9233626351725356865251 : Int) * 3535614366147604383972289 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH5) = N3.frac (9233626351725356865251) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31820529295328439455750601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3535614366147604383972289 + (9233626351725356865251 : Int) * 9) * (31820529295328439455750601 : Int) = (3618717003313132595759548 : Int) * 9 * 3535614366147604383972289 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH5)) = N3.frac (3618717003313132595759548) (31820529295328439455750601) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31820529295328439455750601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31820529295328439455750601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3618717003313132595759548 : Int) * 31820529295328439455750601 = (3618717003313132595759548 : Int) * 31820529295328439455750601 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH5)) = q11EdgeS002G001082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082E2LogY ^ 2) 4 1 q11EdgeS002G001082E2LogH5 q11EdgeS002G001082E2LogH4 q11EdgeS002G001082E2LogH5_exact hBridge32
theorem q11EdgeS002G001082E2LogH3_exact : hsum (q11EdgeS002G001082E2LogY ^ 2) 3 3 = q11EdgeS002G001082E2LogH3 := by
  have hBridge1 : q11EdgeS002G001082E2LogY = N3.frac (-318700313569) (1880322941983) := rfl
  have hInt2 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-318700313569 : Int) * (-318700313569 : Int) * (3535614366147604383972289 : Int) = (101569889868978925517761 : Int) * 1880322941983 * 1880322941983 := rfl
  have hBridge6 : (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) = N3.frac (101569889868978925517761) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E2LogY ^ 2) = (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) := pow_two q11EdgeS002G001082E2LogY
  have hBridge8 : (q11EdgeS002G001082E2LogY ^ 2) = N3.frac (101569889868978925517761) (3535614366147604383972289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E2LogH3 = N3.frac (115077989327438551115420515582915703310549194419885) (787535843604887557966955231334849376327335353669823) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082E2LogH4 = N3.frac (3618717003313132595759548) (31820529295328439455750601) := rfl
  have hInt19 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31820529295328439455750601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (112505120514983936852422175904978482332476479095689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101569889868978925517761 : Int) * (3618717003313132595759548 : Int) * (112505120514983936852422175904978482332476479095689 : Int) = (367552687493516323285477096848174425438959332028 : Int) * 3535614366147604383972289 * 31820529295328439455750601 := rfl
  have hBridge23 : ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH4) = N3.frac (367552687493516323285477096848174425438959332028) (112505120514983936852422175904978482332476479095689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (112505120514983936852422175904978482332476479095689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (787535843604887557966955231334849376327335353669823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 112505120514983936852422175904978482332476479095689 + (367552687493516323285477096848174425438959332028 : Int) * 7) * (787535843604887557966955231334849376327335353669823 : Int) = (115077989327438551115420515582915703310549194419885 : Int) * 7 * 112505120514983936852422175904978482332476479095689 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH4)) = N3.frac (115077989327438551115420515582915703310549194419885) (787535843604887557966955231334849376327335353669823) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (787535843604887557966955231334849376327335353669823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (787535843604887557966955231334849376327335353669823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115077989327438551115420515582915703310549194419885 : Int) * 787535843604887557966955231334849376327335353669823 = (115077989327438551115420515582915703310549194419885 : Int) * 787535843604887557966955231334849376327335353669823 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH4)) = q11EdgeS002G001082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082E2LogY ^ 2) 3 2 q11EdgeS002G001082E2LogH4 q11EdgeS002G001082E2LogH3 q11EdgeS002G001082E2LogH4_exact hBridge32
theorem q11EdgeS002G001082E2LogH2_exact : hsum (q11EdgeS002G001082E2LogY ^ 2) 2 4 = q11EdgeS002G001082E2LogH2 := by
  have hBridge1 : q11EdgeS002G001082E2LogY = N3.frac (-318700313569) (1880322941983) := rfl
  have hInt2 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-318700313569 : Int) * (-318700313569 : Int) * (3535614366147604383972289 : Int) = (101569889868978925517761 : Int) * 1880322941983 * 1880322941983 := rfl
  have hBridge6 : (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) = N3.frac (101569889868978925517761) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E2LogY ^ 2) = (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) := pow_two q11EdgeS002G001082E2LogY
  have hBridge8 : (q11EdgeS002G001082E2LogY ^ 2) = N3.frac (101569889868978925517761) (3535614366147604383972289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E2LogH2 = N3.frac (2842865336017270749852101070507583994046345298461843207805397210196782922272) (13922115212528067104070105154035942457735014192223887628248337866592437674235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082E2LogH3 = N3.frac (115077989327438551115420515582915703310549194419885) (787535843604887557966955231334849376327335353669823) := rfl
  have hInt19 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (787535843604887557966955231334849376327335353669823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2784423042505613420814021030807188491547002838444777525649667573318487534847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101569889868978925517761 : Int) * (115077989327438551115420515582915703310549194419885 : Int) * (2784423042505613420814021030807188491547002838444777525649667573318487534847 : Int) = (11688458702331465807616007940079100499868492003413136431145927375659077485 : Int) * 3535614366147604383972289 * 787535843604887557966955231334849376327335353669823 := rfl
  have hBridge23 : ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH3) = N3.frac (11688458702331465807616007940079100499868492003413136431145927375659077485) (2784423042505613420814021030807188491547002838444777525649667573318487534847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2784423042505613420814021030807188491547002838444777525649667573318487534847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13922115212528067104070105154035942457735014192223887628248337866592437674235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2784423042505613420814021030807188491547002838444777525649667573318487534847 + (11688458702331465807616007940079100499868492003413136431145927375659077485 : Int) * 5) * (13922115212528067104070105154035942457735014192223887628248337866592437674235 : Int) = (2842865336017270749852101070507583994046345298461843207805397210196782922272 : Int) * 5 * 2784423042505613420814021030807188491547002838444777525649667573318487534847 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH3)) = N3.frac (2842865336017270749852101070507583994046345298461843207805397210196782922272) (13922115212528067104070105154035942457735014192223887628248337866592437674235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13922115212528067104070105154035942457735014192223887628248337866592437674235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13922115212528067104070105154035942457735014192223887628248337866592437674235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2842865336017270749852101070507583994046345298461843207805397210196782922272 : Int) * 13922115212528067104070105154035942457735014192223887628248337866592437674235 = (2842865336017270749852101070507583994046345298461843207805397210196782922272 : Int) * 13922115212528067104070105154035942457735014192223887628248337866592437674235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH3)) = q11EdgeS002G001082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082E2LogY ^ 2) 2 3 q11EdgeS002G001082E2LogH3 q11EdgeS002G001082E2LogH2 q11EdgeS002G001082E2LogH3_exact hBridge32
theorem q11EdgeS002G001082E2LogH1_exact : hsum (q11EdgeS002G001082E2LogY ^ 2) 1 5 = q11EdgeS002G001082E2LogH1 := by
  have hBridge1 : q11EdgeS002G001082E2LogY = N3.frac (-318700313569) (1880322941983) := rfl
  have hInt2 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-318700313569 : Int) * (-318700313569 : Int) * (3535614366147604383972289 : Int) = (101569889868978925517761 : Int) * 1880322941983 * 1880322941983 := rfl
  have hBridge6 : (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) = N3.frac (101569889868978925517761) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E2LogY ^ 2) = (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) := pow_two q11EdgeS002G001082E2LogY
  have hBridge8 : (q11EdgeS002G001082E2LogY ^ 2) = N3.frac (101569889868978925517761) (3535614366147604383972289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E2LogH1 = N3.frac (16696493036617059447528974371261193141379693103897983149474024687860823276850510832128546575501564297) (49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082E2LogH2 = N3.frac (2842865336017270749852101070507583994046345298461843207805397210196782922272) (13922115212528067104070105154035942457735014192223887628248337866592437674235) := rfl
  have hInt19 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13922115212528067104070105154035942457735014192223887628248337866592437674235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101569889868978925517761 : Int) * (2842865336017270749852101070507583994046345298461843207805397210196782922272 : Int) * (49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915 : Int) = (288749519091611957229401189030297297888667198681118019329804580554784987603592395010977640218472992 : Int) * 3535614366147604383972289 * 13922115212528067104070105154035942457735014192223887628248337866592437674235 := rfl
  have hBridge23 : ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH2) = N3.frac (288749519091611957229401189030297297888667198681118019329804580554784987603592395010977640218472992) (49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915 + (288749519091611957229401189030297297888667198681118019329804580554784987603592395010977640218472992 : Int) * 3) * (49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915 : Int) = (16696493036617059447528974371261193141379693103897983149474024687860823276850510832128546575501564297 : Int) * 3 * 49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH2)) = N3.frac (16696493036617059447528974371261193141379693103897983149474024687860823276850510832128546575501564297) (49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16696493036617059447528974371261193141379693103897983149474024687860823276850510832128546575501564297 : Int) * 49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915 = (16696493036617059447528974371261193141379693103897983149474024687860823276850510832128546575501564297 : Int) * 49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH2)) = q11EdgeS002G001082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082E2LogY ^ 2) 1 4 q11EdgeS002G001082E2LogH2 q11EdgeS002G001082E2LogH1 q11EdgeS002G001082E2LogH2_exact hBridge32
theorem q11EdgeS002G001082E2LogH0_exact : hsum (q11EdgeS002G001082E2LogY ^ 2) 0 6 = q11EdgeS002G001082E2LogH0 := by
  have hBridge1 : q11EdgeS002G001082E2LogY = N3.frac (-318700313569) (1880322941983) := rfl
  have hInt2 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-318700313569 : Int) * (-318700313569 : Int) * (3535614366147604383972289 : Int) = (101569889868978925517761 : Int) * 1880322941983 * 1880322941983 := rfl
  have hBridge6 : (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) = N3.frac (101569889868978925517761) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E2LogY ^ 2) = (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) := pow_two q11EdgeS002G001082E2LogY
  have hBridge8 : (q11EdgeS002G001082E2LogY ^ 2) = N3.frac (101569889868978925517761) (3535614366147604383972289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E2LogH0 = N3.frac (175730222048811967617150625599518825768237583855639315867657907709026189683269991947779511972727987317838299819877660287520452) (174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082E2LogH1 = N3.frac (16696493036617059447528974371261193141379693103897983149474024687860823276850510832128546575501564297) (49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915) := rfl
  have hInt19 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101569889868978925517761 : Int) * (16696493036617059447528974371261193141379693103897983149474024687860823276850510832128546575501564297 : Int) * (174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435 : Int) = (1695860958927368242466190137679551549480648545069048968145021083994659409813901911956636118654341208918142115103706156979017 : Int) * 3535614366147604383972289 * 49223230552576342470898719546692687530473077715650595390432660321918114867740755311352706805849273915 := rfl
  have hBridge23 : ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH1) = N3.frac (1695860958927368242466190137679551549480648545069048968145021083994659409813901911956636118654341208918142115103706156979017) (174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435 + (1695860958927368242466190137679551549480648545069048968145021083994659409813901911956636118654341208918142115103706156979017 : Int) * 1) * (174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435 : Int) = (175730222048811967617150625599518825768237583855639315867657907709026189683269991947779511972727987317838299819877660287520452 : Int) * 1 * 174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH1)) = N3.frac (175730222048811967617150625599518825768237583855639315867657907709026189683269991947779511972727987317838299819877660287520452) (174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175730222048811967617150625599518825768237583855639315867657907709026189683269991947779511972727987317838299819877660287520452 : Int) * 174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435 = (175730222048811967617150625599518825768237583855639315867657907709026189683269991947779511972727987317838299819877660287520452 : Int) * 174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082E2LogY ^ 2) * q11EdgeS002G001082E2LogH1)) = q11EdgeS002G001082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082E2LogY ^ 2) 0 5 q11EdgeS002G001082E2LogH1 q11EdgeS002G001082E2LogH0 q11EdgeS002G001082E2LogH1_exact hBridge32
theorem q11EdgeS002G001082E2LogP0_exact : (q11EdgeS002G001082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082E2LogP0 := by
  have hBridge1 : q11EdgeS002G001082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082E2LogP1_exact : (q11EdgeS002G001082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082E2LogP1 := by
  have hBridge1 : q11EdgeS002G001082E2LogP1 = N3.frac (101569889868978925517761) (3535614366147604383972289) := rfl
  have hBridge2 : q11EdgeS002G001082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082E2LogY = N3.frac (-318700313569) (1880322941983) := rfl
  have hInt4 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-318700313569 : Int) * (-318700313569 : Int) * (3535614366147604383972289 : Int) = (101569889868978925517761 : Int) * 1880322941983 * 1880322941983 := rfl
  have hBridge8 : (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) = N3.frac (101569889868978925517761) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E2LogY ^ 2) = (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) := pow_two q11EdgeS002G001082E2LogY
  have hBridge10 : (q11EdgeS002G001082E2LogY ^ 2) = N3.frac (101569889868978925517761) (3535614366147604383972289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (101569889868978925517761 : Int) * (3535614366147604383972289 : Int) = (101569889868978925517761 : Int) * 1 * 3535614366147604383972289 := rfl
  have hBridge15 : (q11EdgeS002G001082E2LogP0 * (q11EdgeS002G001082E2LogY ^ 2)) = N3.frac (101569889868978925517761) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101569889868978925517761 : Int) * 3535614366147604383972289 = (101569889868978925517761 : Int) * 3535614366147604383972289 := rfl
  have hBridge19 : (q11EdgeS002G001082E2LogP0 * (q11EdgeS002G001082E2LogY ^ 2)) = q11EdgeS002G001082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E2LogY ^ 2) 0 q11EdgeS002G001082E2LogP0 q11EdgeS002G001082E2LogP1 q11EdgeS002G001082E2LogP0_exact hBridge19
theorem q11EdgeS002G001082E2LogP2_exact : (q11EdgeS002G001082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082E2LogP2 := by
  have hBridge1 : q11EdgeS002G001082E2LogP2 = N3.frac (10316442527996507771480877591060419641926453121) (12500568946109326316935797322775386925830719899521) := rfl
  have hBridge2 : q11EdgeS002G001082E2LogP1 = N3.frac (101569889868978925517761) (3535614366147604383972289) := rfl
  have hBridge3 : q11EdgeS002G001082E2LogY = N3.frac (-318700313569) (1880322941983) := rfl
  have hInt4 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-318700313569 : Int) * (-318700313569 : Int) * (3535614366147604383972289 : Int) = (101569889868978925517761 : Int) * 1880322941983 * 1880322941983 := rfl
  have hBridge8 : (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) = N3.frac (101569889868978925517761) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E2LogY ^ 2) = (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) := pow_two q11EdgeS002G001082E2LogY
  have hBridge10 : (q11EdgeS002G001082E2LogY ^ 2) = N3.frac (101569889868978925517761) (3535614366147604383972289) := hBridge9.trans hBridge8
  have hInt11 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12500568946109326316935797322775386925830719899521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101569889868978925517761 : Int) * (101569889868978925517761 : Int) * (12500568946109326316935797322775386925830719899521 : Int) = (10316442527996507771480877591060419641926453121 : Int) * 3535614366147604383972289 * 3535614366147604383972289 := rfl
  have hBridge15 : (q11EdgeS002G001082E2LogP1 * (q11EdgeS002G001082E2LogY ^ 2)) = N3.frac (10316442527996507771480877591060419641926453121) (12500568946109326316935797322775386925830719899521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12500568946109326316935797322775386925830719899521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12500568946109326316935797322775386925830719899521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10316442527996507771480877591060419641926453121 : Int) * 12500568946109326316935797322775386925830719899521 = (10316442527996507771480877591060419641926453121 : Int) * 12500568946109326316935797322775386925830719899521 := rfl
  have hBridge19 : (q11EdgeS002G001082E2LogP1 * (q11EdgeS002G001082E2LogY ^ 2)) = q11EdgeS002G001082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E2LogY ^ 2) 1 q11EdgeS002G001082E2LogP1 q11EdgeS002G001082E2LogP2 q11EdgeS002G001082E2LogP1_exact hBridge19
theorem q11EdgeS002G001082E2LogP3_exact : (q11EdgeS002G001082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082E2LogP3 := by
  have hBridge1 : q11EdgeS002G001082E2LogP3 = N3.frac (1047839931408255829881089429300192742729873322578841665372957219382081) (44197191150882752711333667155669658595984172038805992470629644020928373569) := rfl
  have hBridge2 : q11EdgeS002G001082E2LogP2 = N3.frac (10316442527996507771480877591060419641926453121) (12500568946109326316935797322775386925830719899521) := rfl
  have hBridge3 : q11EdgeS002G001082E2LogY = N3.frac (-318700313569) (1880322941983) := rfl
  have hInt4 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-318700313569 : Int) * (-318700313569 : Int) * (3535614366147604383972289 : Int) = (101569889868978925517761 : Int) * 1880322941983 * 1880322941983 := rfl
  have hBridge8 : (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) = N3.frac (101569889868978925517761) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E2LogY ^ 2) = (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) := pow_two q11EdgeS002G001082E2LogY
  have hBridge10 : (q11EdgeS002G001082E2LogY ^ 2) = N3.frac (101569889868978925517761) (3535614366147604383972289) := hBridge9.trans hBridge8
  have hInt11 : (12500568946109326316935797322775386925830719899521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44197191150882752711333667155669658595984172038805992470629644020928373569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10316442527996507771480877591060419641926453121 : Int) * (101569889868978925517761 : Int) * (44197191150882752711333667155669658595984172038805992470629644020928373569 : Int) = (1047839931408255829881089429300192742729873322578841665372957219382081 : Int) * 12500568946109326316935797322775386925830719899521 * 3535614366147604383972289 := rfl
  have hBridge15 : (q11EdgeS002G001082E2LogP2 * (q11EdgeS002G001082E2LogY ^ 2)) = N3.frac (1047839931408255829881089429300192742729873322578841665372957219382081) (44197191150882752711333667155669658595984172038805992470629644020928373569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44197191150882752711333667155669658595984172038805992470629644020928373569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44197191150882752711333667155669658595984172038805992470629644020928373569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1047839931408255829881089429300192742729873322578841665372957219382081 : Int) * 44197191150882752711333667155669658595984172038805992470629644020928373569 = (1047839931408255829881089429300192742729873322578841665372957219382081 : Int) * 44197191150882752711333667155669658595984172038805992470629644020928373569 := rfl
  have hBridge19 : (q11EdgeS002G001082E2LogP2 * (q11EdgeS002G001082E2LogY ^ 2)) = q11EdgeS002G001082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E2LogY ^ 2) 2 q11EdgeS002G001082E2LogP2 q11EdgeS002G001082E2LogP3 q11EdgeS002G001082E2LogP2_exact hBridge19
theorem q11EdgeS002G001082E2LogP4_exact : (q11EdgeS002G001082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082E2LogP4 := by
  have hBridge1 : q11EdgeS002G001082E2LogP4 = N3.frac (106428986433454976034375674434015841394886526232498121609808407867132343833806614507410640641) (156264223976432833240948316021246627080866913383017763144230667688628936088065889877310180336029441) := rfl
  have hBridge2 : q11EdgeS002G001082E2LogP3 = N3.frac (1047839931408255829881089429300192742729873322578841665372957219382081) (44197191150882752711333667155669658595984172038805992470629644020928373569) := rfl
  have hBridge3 : q11EdgeS002G001082E2LogY = N3.frac (-318700313569) (1880322941983) := rfl
  have hInt4 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-318700313569 : Int) * (-318700313569 : Int) * (3535614366147604383972289 : Int) = (101569889868978925517761 : Int) * 1880322941983 * 1880322941983 := rfl
  have hBridge8 : (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) = N3.frac (101569889868978925517761) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E2LogY ^ 2) = (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) := pow_two q11EdgeS002G001082E2LogY
  have hBridge10 : (q11EdgeS002G001082E2LogY ^ 2) = N3.frac (101569889868978925517761) (3535614366147604383972289) := hBridge9.trans hBridge8
  have hInt11 : (44197191150882752711333667155669658595984172038805992470629644020928373569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (156264223976432833240948316021246627080866913383017763144230667688628936088065889877310180336029441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1047839931408255829881089429300192742729873322578841665372957219382081 : Int) * (101569889868978925517761 : Int) * (156264223976432833240948316021246627080866913383017763144230667688628936088065889877310180336029441 : Int) = (106428986433454976034375674434015841394886526232498121609808407867132343833806614507410640641 : Int) * 44197191150882752711333667155669658595984172038805992470629644020928373569 * 3535614366147604383972289 := rfl
  have hBridge15 : (q11EdgeS002G001082E2LogP3 * (q11EdgeS002G001082E2LogY ^ 2)) = N3.frac (106428986433454976034375674434015841394886526232498121609808407867132343833806614507410640641) (156264223976432833240948316021246627080866913383017763144230667688628936088065889877310180336029441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (156264223976432833240948316021246627080866913383017763144230667688628936088065889877310180336029441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (156264223976432833240948316021246627080866913383017763144230667688628936088065889877310180336029441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106428986433454976034375674434015841394886526232498121609808407867132343833806614507410640641 : Int) * 156264223976432833240948316021246627080866913383017763144230667688628936088065889877310180336029441 = (106428986433454976034375674434015841394886526232498121609808407867132343833806614507410640641 : Int) * 156264223976432833240948316021246627080866913383017763144230667688628936088065889877310180336029441 := rfl
  have hBridge19 : (q11EdgeS002G001082E2LogP3 * (q11EdgeS002G001082E2LogY ^ 2)) = q11EdgeS002G001082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E2LogY ^ 2) 3 q11EdgeS002G001082E2LogP3 q11EdgeS002G001082E2LogP4 q11EdgeS002G001082E2LogP3_exact hBridge19
theorem q11EdgeS002G001082E2LogP5_exact : (q11EdgeS002G001082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082E2LogP5 := by
  have hBridge1 : q11EdgeS002G001082E2LogP5 = N3.frac (10809980430913074077197264991587745297075682495959892523575101788006398578667790326109448455599908420748931633924801) (552490035205982855157728366545521505456371223208159577458771068650893746899860603288326590012932209869587802237377632160449) := rfl
  have hBridge2 : q11EdgeS002G001082E2LogP4 = N3.frac (106428986433454976034375674434015841394886526232498121609808407867132343833806614507410640641) (156264223976432833240948316021246627080866913383017763144230667688628936088065889877310180336029441) := rfl
  have hBridge3 : q11EdgeS002G001082E2LogY = N3.frac (-318700313569) (1880322941983) := rfl
  have hInt4 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-318700313569 : Int) * (-318700313569 : Int) * (3535614366147604383972289 : Int) = (101569889868978925517761 : Int) * 1880322941983 * 1880322941983 := rfl
  have hBridge8 : (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) = N3.frac (101569889868978925517761) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E2LogY ^ 2) = (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) := pow_two q11EdgeS002G001082E2LogY
  have hBridge10 : (q11EdgeS002G001082E2LogY ^ 2) = N3.frac (101569889868978925517761) (3535614366147604383972289) := hBridge9.trans hBridge8
  have hInt11 : (156264223976432833240948316021246627080866913383017763144230667688628936088065889877310180336029441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (552490035205982855157728366545521505456371223208159577458771068650893746899860603288326590012932209869587802237377632160449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106428986433454976034375674434015841394886526232498121609808407867132343833806614507410640641 : Int) * (101569889868978925517761 : Int) * (552490035205982855157728366545521505456371223208159577458771068650893746899860603288326590012932209869587802237377632160449 : Int) = (10809980430913074077197264991587745297075682495959892523575101788006398578667790326109448455599908420748931633924801 : Int) * 156264223976432833240948316021246627080866913383017763144230667688628936088065889877310180336029441 * 3535614366147604383972289 := rfl
  have hBridge15 : (q11EdgeS002G001082E2LogP4 * (q11EdgeS002G001082E2LogY ^ 2)) = N3.frac (10809980430913074077197264991587745297075682495959892523575101788006398578667790326109448455599908420748931633924801) (552490035205982855157728366545521505456371223208159577458771068650893746899860603288326590012932209869587802237377632160449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (552490035205982855157728366545521505456371223208159577458771068650893746899860603288326590012932209869587802237377632160449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (552490035205982855157728366545521505456371223208159577458771068650893746899860603288326590012932209869587802237377632160449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10809980430913074077197264991587745297075682495959892523575101788006398578667790326109448455599908420748931633924801 : Int) * 552490035205982855157728366545521505456371223208159577458771068650893746899860603288326590012932209869587802237377632160449 = (10809980430913074077197264991587745297075682495959892523575101788006398578667790326109448455599908420748931633924801 : Int) * 552490035205982855157728366545521505456371223208159577458771068650893746899860603288326590012932209869587802237377632160449 := rfl
  have hBridge19 : (q11EdgeS002G001082E2LogP4 * (q11EdgeS002G001082E2LogY ^ 2)) = q11EdgeS002G001082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E2LogY ^ 2) 4 q11EdgeS002G001082E2LogP4 q11EdgeS002G001082E2LogP5 q11EdgeS002G001082E2LogP4_exact hBridge19
theorem q11EdgeS002G001082E2LogP6_exact : (q11EdgeS002G001082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082E2LogP6 := by
  have hBridge1 : q11EdgeS002G001082E2LogP6 = N3.frac (1097968521853658282392569794237383716198035166449984043811199664814030456331191638170455785684105865032507074307049161898943695531463890561) (1953391705627668703142768969768584355137495582010058977322986158265453049212991989860855249163415030530998212824550161849012900992955692243617797761) := rfl
  have hBridge2 : q11EdgeS002G001082E2LogP5 = N3.frac (10809980430913074077197264991587745297075682495959892523575101788006398578667790326109448455599908420748931633924801) (552490035205982855157728366545521505456371223208159577458771068650893746899860603288326590012932209869587802237377632160449) := rfl
  have hBridge3 : q11EdgeS002G001082E2LogY = N3.frac (-318700313569) (1880322941983) := rfl
  have hInt4 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-318700313569 : Int) * (-318700313569 : Int) * (3535614366147604383972289 : Int) = (101569889868978925517761 : Int) * 1880322941983 * 1880322941983 := rfl
  have hBridge8 : (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) = N3.frac (101569889868978925517761) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E2LogY ^ 2) = (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) := pow_two q11EdgeS002G001082E2LogY
  have hBridge10 : (q11EdgeS002G001082E2LogY ^ 2) = N3.frac (101569889868978925517761) (3535614366147604383972289) := hBridge9.trans hBridge8
  have hInt11 : (552490035205982855157728366545521505456371223208159577458771068650893746899860603288326590012932209869587802237377632160449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1953391705627668703142768969768584355137495582010058977322986158265453049212991989860855249163415030530998212824550161849012900992955692243617797761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10809980430913074077197264991587745297075682495959892523575101788006398578667790326109448455599908420748931633924801 : Int) * (101569889868978925517761 : Int) * (1953391705627668703142768969768584355137495582010058977322986158265453049212991989860855249163415030530998212824550161849012900992955692243617797761 : Int) = (1097968521853658282392569794237383716198035166449984043811199664814030456331191638170455785684105865032507074307049161898943695531463890561 : Int) * 552490035205982855157728366545521505456371223208159577458771068650893746899860603288326590012932209869587802237377632160449 * 3535614366147604383972289 := rfl
  have hBridge15 : (q11EdgeS002G001082E2LogP5 * (q11EdgeS002G001082E2LogY ^ 2)) = N3.frac (1097968521853658282392569794237383716198035166449984043811199664814030456331191638170455785684105865032507074307049161898943695531463890561) (1953391705627668703142768969768584355137495582010058977322986158265453049212991989860855249163415030530998212824550161849012900992955692243617797761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1953391705627668703142768969768584355137495582010058977322986158265453049212991989860855249163415030530998212824550161849012900992955692243617797761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1953391705627668703142768969768584355137495582010058977322986158265453049212991989860855249163415030530998212824550161849012900992955692243617797761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1097968521853658282392569794237383716198035166449984043811199664814030456331191638170455785684105865032507074307049161898943695531463890561 : Int) * 1953391705627668703142768969768584355137495582010058977322986158265453049212991989860855249163415030530998212824550161849012900992955692243617797761 = (1097968521853658282392569794237383716198035166449984043811199664814030456331191638170455785684105865032507074307049161898943695531463890561 : Int) * 1953391705627668703142768969768584355137495582010058977322986158265453049212991989860855249163415030530998212824550161849012900992955692243617797761 := rfl
  have hBridge19 : (q11EdgeS002G001082E2LogP5 * (q11EdgeS002G001082E2LogY ^ 2)) = q11EdgeS002G001082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E2LogY ^ 2) 5 q11EdgeS002G001082E2LogP5 q11EdgeS002G001082E2LogP6 q11EdgeS002G001082E2LogP5_exact hBridge19
def q11EdgeS002G001082E2LogPositive : QI := ⟨((-950298125903 : Rat) / 549755813888), ((-1900596251373 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082E2LogPositive_exact : logPos q11EdgeS002G001082E2LogArgument q11EdgeS002G001082E2LogK = q11EdgeS002G001082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082E2LogArgument q11EdgeS002G001082E2LogK q11EdgeS002G001082E2LogDown q11EdgeS002G001082E2LogUp q11EdgeS002G001082E2LogY q11EdgeS002G001082E2LogH0 q11EdgeS002G001082E2LogP6 q11EdgeS002G001082E2LogPositive
    q11EdgeS002G001082E2LogDown_exact q11EdgeS002G001082E2LogUp_exact q11EdgeS002G001082E2LogY_exact q11EdgeS002G001082E2LogH0_exact q11EdgeS002G001082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082E2LogDown = N3.frac (780811314207) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G001082E2LogUp = N3.frac (24400353569) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G001082E2LogY = N3.frac (-318700313569) (1880322941983) := rfl
  have hBridge7 : q11EdgeS002G001082E2LogH0 = N3.frac (175730222048811967617150625599518825768237583855639315867657907709026189683269991947779511972727987317838299819877660287520452) (174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435) := rfl
  have hBridge8 : q11EdgeS002G001082E2LogP6 = N3.frac (1097968521853658282392569794237383716198035166449984043811199664814030456331191638170455785684105865032507074307049161898943695531463890561) (1953391705627668703142768969768584355137495582010058977322986158265453049212991989860855249163415030530998212824550161849012900992955692243617797761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (780811314207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 780811314206 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1880322941983 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1880322941982 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-318700313569 : Int) * 1 < (0 : Int) * 1880322941983 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318700313568 rfl
  have hBridge16 : q11EdgeS002G001082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G001082E2LogY) = N3.frac (318700313569) (1880322941983) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-318700313569) (1880322941983))
  have hInt18 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (327240801850663552198169959819845117427306524524356300053937594808400018773921483709326601786223532046672351394692886194731565891882565605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-318700313569 : Int) * (175730222048811967617150625599518825768237583855639315867657907709026189683269991947779511972727987317838299819877660287520452 : Int) * (327240801850663552198169959819845117427306524524356300053937594808400018773921483709326601786223532046672351394692886194731565891882565605 : Int) = (-56005276870506371703505778120871168387855995295283181995987212492489109063691419227045435538982199334537321419832846552850826749900613188 : Int) * 1880322941983 * 174034361089884599374684435461839274218756935310570266899512886625031530273456090035822875854073646108920157704773954130541435 := rfl
  have hBridge22 : (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogH0) = N3.frac (-56005276870506371703505778120871168387855995295283181995987212492489109063691419227045435538982199334537321419832846552850826749900613188) (327240801850663552198169959819845117427306524524356300053937594808400018773921483709326601786223532046672351394692886194731565891882565605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (327240801850663552198169959819845117427306524524356300053937594808400018773921483709326601786223532046672351394692886194731565891882565605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (327240801850663552198169959819845117427306524524356300053937594808400018773921483709326601786223532046672351394692886194731565891882565605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-56005276870506371703505778120871168387855995295283181995987212492489109063691419227045435538982199334537321419832846552850826749900613188 : Int) * (327240801850663552198169959819845117427306524524356300053937594808400018773921483709326601786223532046672351394692886194731565891882565605 : Int) = (-112010553741012743407011556241742336775711990590566363991974424984978218127382838454090871077964398669074642839665693105701653499801226376 : Int) * 1 * 327240801850663552198169959819845117427306524524356300053937594808400018773921483709326601786223532046672351394692886194731565891882565605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogH0)) = N3.frac (-112010553741012743407011556241742336775711990590566363991974424984978218127382838454090871077964398669074642839665693105701653499801226376) (327240801850663552198169959819845117427306524524356300053937594808400018773921483709326601786223532046672351394692886194731565891882565605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1953391705627668703142768969768584355137495582010058977322986158265453049212991989860855249163415030530998212824550161849012900992955692243617797761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3673007238771008313499065627308146521341242573239818944939297614720483529768531181160976648915461049739288326215973320536494745039595949198285751441383030300063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (318700313569 : Int) * (1097968521853658282392569794237383716198035166449984043811199664814030456331191638170455785684105865032507074307049161898943695531463890561 : Int) * (3673007238771008313499065627308146521341242573239818944939297614720483529768531181160976648915461049739288326215973320536494745039595949198285751441383030300063 : Int) = (349922912203652323728285944979171999574488312049299023317675967010299202503466936400355048369174800365251996959867351284292003255753206027391399322209 : Int) * 1880322941983 * 1953391705627668703142768969768584355137495582010058977322986158265453049212991989860855249163415030530998212824550161849012900992955692243617797761 := rfl
  have hBridge32 : ((-q11EdgeS002G001082E2LogY) * q11EdgeS002G001082E2LogP6) = N3.frac (349922912203652323728285944979171999574488312049299023317675967010299202503466936400355048369174800365251996959867351284292003255753206027391399322209) (3673007238771008313499065627308146521341242573239818944939297614720483529768531181160976648915461049739288326215973320536494745039595949198285751441383030300063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1880322941983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-318700313569 : Int) * (-318700313569 : Int) * (3535614366147604383972289 : Int) = (101569889868978925517761 : Int) * 1880322941983 * 1880322941983 := rfl
  have hBridge37 : (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) = N3.frac (101569889868978925517761) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G001082E2LogY ^ 2) = (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogY) := pow_two q11EdgeS002G001082E2LogY
  have hBridge39 : (q11EdgeS002G001082E2LogY ^ 2) = N3.frac (101569889868978925517761) (3535614366147604383972289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3535614366147604383972289 - (101569889868978925517761 : Int) * 1) * (3535614366147604383972289 : Int) = (3434044476278625458454528 : Int) * 1 * 3535614366147604383972289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G001082E2LogY ^ 2)) = N3.frac (3434044476278625458454528) (3535614366147604383972289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3673007238771008313499065627308146521341242573239818944939297614720483529768531181160976648915461049739288326215973320536494745039595949198285751441383030300063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3535614366147604383972289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3567490374629394815242322840784703160466631875971002867593678367419786572307004408129847371846527938310435282071258325113992790075953224020824620589250066251776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3434044476278625458454528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (349922912203652323728285944979171999574488312049299023317675967010299202503466936400355048369174800365251996959867351284292003255753206027391399322209 : Int) * 3535614366147604383972289 * (3567490374629394815242322840784703160466631875971002867593678367419786572307004408129847371846527938310435282071258325113992790075953224020824620589250066251776 : Int) = (349922912203652323728285944979171999574488312049299023317675967010299202503466936400355048369174800365251996959867351284292003255753206027391399322209 : Int) * 3673007238771008313499065627308146521341242573239818944939297614720483529768531181160976648915461049739288326215973320536494745039595949198285751441383030300063 * (3434044476278625458454528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G001082E2LogY) * q11EdgeS002G001082E2LogP6) / ((1 : Rat) - (q11EdgeS002G001082E2LogY ^ 2))) = N3.frac (349922912203652323728285944979171999574488312049299023317675967010299202503466936400355048369174800365251996959867351284292003255753206027391399322209) (3567490374629394815242322840784703160466631875971002867593678367419786572307004408129847371846527938310435282071258325113992790075953224020824620589250066251776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3567490374629394815242322840784703160466631875971002867593678367419786572307004408129847371846527938310435282071258325113992790075953224020824620589250066251776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1783745187314697407621161420392351580233315937985501433796839183709893286153502204064923685923263969155217641035629162556996395037976612010412310294625033125888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (349922912203652323728285944979171999574488312049299023317675967010299202503466936400355048369174800365251996959867351284292003255753206027391399322209 : Int) * (1783745187314697407621161420392351580233315937985501433796839183709893286153502204064923685923263969155217641035629162556996395037976612010412310294625033125888 : Int) = (349922912203652323728285944979171999574488312049299023317675967010299202503466936400355048369174800365251996959867351284292003255753206027391399322209 : Int) * 1 * 3567490374629394815242322840784703160466631875971002867593678367419786572307004408129847371846527938310435282071258325113992790075953224020824620589250066251776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G001082E2LogY) * q11EdgeS002G001082E2LogP6) / ((1 : Rat) - (q11EdgeS002G001082E2LogY ^ 2)))) = N3.frac (349922912203652323728285944979171999574488312049299023317675967010299202503466936400355048369174800365251996959867351284292003255753206027391399322209) (1783745187314697407621161420392351580233315937985501433796839183709893286153502204064923685923263969155217641035629162556996395037976612010412310294625033125888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G001082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G001082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G001082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G001082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((24400353569 : Int) * 1099511627776 - (780811314207 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G001082E2LogUp - q11EdgeS002G001082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (780811314207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (780811314207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (780811314207 : Int) = (1 : Int) * 1099511627776 * (780811314207 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G001082E2LogUp - q11EdgeS002G001082E2LogDown) / q11EdgeS002G001082E2LogDown) = N3.frac (1) (780811314207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (327240801850663552198169959819845117427306524524356300053937594808400018773921483709326601786223532046672351394692886194731565891882565605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1783745187314697407621161420392351580233315937985501433796839183709893286153502204064923685923263969155217641035629162556996395037976612010412310294625033125888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-112010553741012743407011556241742336775711990590566363991974424984978218127382838454090871077964398669074642839665693105701653499801226376 : Int) * 1783745187314697407621161420392351580233315937985501433796839183709893286153502204064923685923263969155217641035629162556996395037976612010412310294625033125888 - (349922912203652323728285944979171999574488312049299023317675967010299202503466936400355048369174800365251996959867351284292003255753206027391399322209 : Int) * 327240801850663552198169959819845117427306524524356300053937594808400018773921483709326601786223532046672351394692886194731565891882565605) * (187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240 : Int) = (-64108203929947728786431606719224808843549022987332615678913755074814037155903491482165571765691606128559242206921033362784652030542260726556766590531485600537033 : Int) * 327240801850663552198169959819845117427306524524356300053937594808400018773921483709326601786223532046672351394692886194731565891882565605 * 1783745187314697407621161420392351580233315937985501433796839183709893286153502204064923685923263969155217641035629162556996395037976612010412310294625033125888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082E2LogY) * q11EdgeS002G001082E2LogP6) / ((1 : Rat) - (q11EdgeS002G001082E2LogY ^ 2))))) = N3.frac (-64108203929947728786431606719224808843549022987332615678913755074814037155903491482165571765691606128559242206921033362784652030542260726556766590531485600537033) (187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G001082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17861675707630465297720141328925792305421655033920064024798213414148215775119565146142672254747649837617669325708490568970167301081423212155656107038081024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-64108203929947728786431606719224808843549022987332615678913755074814037155903491482165571765691606128559242206921033362784652030542260726556766590531485600537033 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240) * (17861675707630465297720141328925792305421655033920064024798213414148215775119565146142672254747649837617669325708490568970167301081423212155656107038081024000000000000000000000 : Int) = (-30875375069532783069340876515985719169708267177689707773337001077150379674608728229559256652192546030001099674930064003495080553584735947305044559727105967458645873401528333689 : Int) * 187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082E2LogY) * q11EdgeS002G001082E2LogP6) / ((1 : Rat) - (q11EdgeS002G001082E2LogY ^ 2))))) + ((q11EdgeS002G001082E2LogK : Rat) * L2.hi)) = N3.frac (-30875375069532783069340876515985719169708267177689707773337001077150379674608728229559256652192546030001099674930064003495080553584735947305044559727105967458645873401528333689) (17861675707630465297720141328925792305421655033920064024798213414148215775119565146142672254747649837617669325708490568970167301081423212155656107038081024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (327240801850663552198169959819845117427306524524356300053937594808400018773921483709326601786223532046672351394692886194731565891882565605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1783745187314697407621161420392351580233315937985501433796839183709893286153502204064923685923263969155217641035629162556996395037976612010412310294625033125888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-112010553741012743407011556241742336775711990590566363991974424984978218127382838454090871077964398669074642839665693105701653499801226376 : Int) * 1783745187314697407621161420392351580233315937985501433796839183709893286153502204064923685923263969155217641035629162556996395037976612010412310294625033125888 + (349922912203652323728285944979171999574488312049299023317675967010299202503466936400355048369174800365251996959867351284292003255753206027391399322209 : Int) * 327240801850663552198169959819845117427306524524356300053937594808400018773921483709326601786223532046672351394692886194731565891882565605) * (187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240 : Int) = (-64108203856463917223664618736284760397922903076690070148560960178102084083740658956437515121617045971032534130218114001212508260840940042848593324779291742873143 : Int) * 327240801850663552198169959819845117427306524524356300053937594808400018773921483709326601786223532046672351394692886194731565891882565605 * 1783745187314697407621161420392351580233315937985501433796839183709893286153502204064923685923263969155217641035629162556996395037976612010412310294625033125888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082E2LogY) * q11EdgeS002G001082E2LogP6) / ((1 : Rat) - (q11EdgeS002G001082E2LogY ^ 2))))) = N3.frac (-64108203856463917223664618736284760397922903076690070148560960178102084083740658956437515121617045971032534130218114001212508260840940042848593324779291742873143) (187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (780811314207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-64108203856463917223664618736284760397922903076690070148560960178102084083740658956437515121617045971032534130218114001212508260840940042848593324779291742873143 : Int) * 780811314207 + (1 : Int) * 187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240) * (187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240 : Int) = (-64108203856224047179186254365922677600956354796176267707140240005014813682763254802117339541422340132124008006956492122621766768075888827829157857490365969376823 : Int) * 187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240 * 780811314207 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082E2LogY) * q11EdgeS002G001082E2LogP6) / ((1 : Rat) - (q11EdgeS002G001082E2LogY ^ 2))))) + ((q11EdgeS002G001082E2LogUp - q11EdgeS002G001082E2LogDown) / q11EdgeS002G001082E2LogDown)) = N3.frac (-64108203856224047179186254365922677600956354796176267707140240005014813682763254802117339541422340132124008006956492122621766768075888827829157857490365969376823) (187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G001082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17861675707630465297720141328925792305421655033920064024798213414148215775119565146142672254747649837617669325708490568970167301081423212155656107038081024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-64108203856224047179186254365922677600956354796176267707140240005014813682763254802117339541422340132124008006956492122621766768075888827829157857490365969376823 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240) * (17861675707630465297720141328925792305421655033920064024798213414148215775119565146142672254747649837617669325708490568970167301081423212155656107038081024000000000000000000000 : Int) = (-30875375062501944903330979394304675764347748522919930303356521701618593826540722390342327234166432380700632357920288205299672593924791983027340513859272379842450520354932640391 : Int) * 187293244668043227800221949141196915924498173488477650548668114289538795046117731426816987021942716761297852308741062068484621478987544261093292580935628478218240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082E2LogY) * q11EdgeS002G001082E2LogP6) / ((1 : Rat) - (q11EdgeS002G001082E2LogY ^ 2))))) + ((q11EdgeS002G001082E2LogUp - q11EdgeS002G001082E2LogDown) / q11EdgeS002G001082E2LogDown)) + ((q11EdgeS002G001082E2LogK : Rat) * L2.lo)) = N3.frac (-30875375062501944903330979394304675764347748522919930303356521701618593826540722390342327234166432380700632357920288205299672593924791983027340513859272379842450520354932640391) (17861675707630465297720141328925792305421655033920064024798213414148215775119565146142672254747649837617669325708490568970167301081423212155656107038081024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17861675707630465297720141328925792305421655033920064024798213414148215775119565146142672254747649837617669325708490568970167301081423212155656107038081024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1900596251806 : Int) * 17861675707630465297720141328925792305421655033920064024798213414148215775119565146142672254747649837617669325708490568970167301081423212155656107038081024000000000000000000000 ≤ (-30875375069532783069340876515985719169708267177689707773337001077150379674608728229559256652192546030001099674930064003495080553584735947305044559727105967458645873401528333689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225562216173869402882854547289094267681451647500544667489956769298516675498625585311504943191226266717439331860929187899834070533830197526794091235319115540359779422711054336 rfl
  have hInt115 : (-30875375069532783069340876515985719169708267177689707773337001077150379674608728229559256652192546030001099674930064003495080553584735947305044559727105967458645873401528333689 : Int) * 1099511627776 < ((-1900596251806 : Int)+1) * 17861675707630465297720141328925792305421655033920064024798213414148215775119565146142672254747649837617669325708490568970167301081423212155656107038081024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17636113491456595894837286781636698037740203386419519357308256644849699099620939560831167311556423570900229993847561381070333230547593014628862015802761908459640220577288945663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082E2LogY) * q11EdgeS002G001082E2LogP6) / ((1 : Rat) - (q11EdgeS002G001082E2LogY ^ 2))))) + ((q11EdgeS002G001082E2LogK : Rat) * L2.hi))) = N3.frac (-1900596251806) 1099511627776 := root129_rdn_cert (-1900596251806 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17861675707630465297720141328925792305421655033920064024798213414148215775119565146142672254747649837617669325708490568970167301081423212155656107038081024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1900596251373 : Int)-1) * 17861675707630465297720141328925792305421655033920064024798213414148215775119565146142672254747649837617669325708490568970167301081423212155656107038081024000000000000000000000 < (-30875375062501944903330979394304675764347748522919930303356521701618593826540722390342327234166432380700632357920288205299672593924791983027340513859272379842450520354932640391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14469973058981359973602976561400888555058289541560739090411605294763026847525484042069666309734919858790291404435692446879491591283774122406030329353184915809791292857944899583 rfl
  have hInt119 : (-30875375062501944903330979394304675764347748522919930303356521701618593826540722390342327234166432380700632357920288205299672593924791983027340513859272379842450520354932640391 : Int) * 1099511627776 ≤ (-1900596251373 : Int) * 17861675707630465297720141328925792305421655033920064024798213414148215775119565146142672254747649837617669325708490568970167301081423212155656107038081024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3391702648649105324117164767524903750363365492359324934386608119385188927594081104073005945012729978827377921272798122090675709797649089749625777684896108190208707142055100416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082E2LogY) * q11EdgeS002G001082E2LogP6) / ((1 : Rat) - (q11EdgeS002G001082E2LogY ^ 2))))) + ((q11EdgeS002G001082E2LogUp - q11EdgeS002G001082E2LogDown) / q11EdgeS002G001082E2LogDown)) + ((q11EdgeS002G001082E2LogK : Rat) * L2.lo))) = N3.frac (-1900596251373) 1099511627776 := root129_rup_cert (-1900596251373 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G001082E2LogPositive.lo = N3.frac (-950298125903) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G001082E2LogPositive.hi = N3.frac (-1900596251373) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1900596251806 : Int) * 549755813888 = (-950298125903 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082E2LogY) * q11EdgeS002G001082E2LogP6) / ((1 : Rat) - (q11EdgeS002G001082E2LogY ^ 2))))) + ((q11EdgeS002G001082E2LogK : Rat) * L2.hi))) = q11EdgeS002G001082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1900596251373 : Int) * 1099511627776 = (-1900596251373 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G001082E2LogY * q11EdgeS002G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082E2LogY) * q11EdgeS002G001082E2LogP6) / ((1 : Rat) - (q11EdgeS002G001082E2LogY ^ 2))))) + ((q11EdgeS002G001082E2LogUp - q11EdgeS002G001082E2LogDown) / q11EdgeS002G001082E2LogDown)) + ((q11EdgeS002G001082E2LogK : Rat) * L2.lo))) = q11EdgeS002G001082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G001082E2LogValue : QI := ⟨((-950298125903 : Rat) / 549755813888), ((-1900596251373 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082E2LogValue_exact : logI q11EdgeS002G001082E2LogArgument = q11EdgeS002G001082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082E2LogArgument q11EdgeS002G001082E2LogK q11EdgeS002G001082E2LogPositive q11EdgeS002G001082E2LogValue q11EdgeS002G001082E2LogK_exact q11EdgeS002G001082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082E2LogArgument = N3.frac (4473242906774969069370469336126949869682561) (25196267012908894844929516528876464025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25196267012908894844929516528876464025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25196267012908894844929516528876464024999999 rfl
  have hInt7 : (0 : Int) * 25196267012908894844929516528876464025000000 < (4473242906774969069370469336126949869682561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4473242906774969069370469336126949869682560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082E2LogPositive.lo = N3.frac (-950298125903) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G001082E2LogPositive.hi = N3.frac (-1900596251373) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G001082E2LogValue.lo = N3.frac (-950298125903) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G001082E2LogValue.hi = N3.frac (-1900596251373) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-950298125903 : Int) * 549755813888 = (-950298125903 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G001082E2LogPositive.lo = q11EdgeS002G001082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1900596251373 : Int) * 1099511627776 = (-1900596251373 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G001082E2LogPositive.hi = q11EdgeS002G001082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082E2AtanMagnitude : Rat := ((1989881170641492998081 : Rat) / 716669961350000000000)
def q11EdgeS002G001082E2AtanReduced : Rat := ((716669961350000000000 : Rat) / 1989881170641492998081)
def q11EdgeS002G001082E2AtanRatio : Rat := ((876798674758507001919 : Rat) / 8676194643915971992324)
def q11EdgeS002G001082E2AtanDown : Rat := ((55557210141 : Rat) / 549755813888)
def q11EdgeS002G001082E2AtanUp : Rat := ((111114420283 : Rat) / 1099511627776)
def q11EdgeS002G001082E2AtanIndex : Nat := 1
theorem q11EdgeS002G001082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082E2AtanArgument = q11EdgeS002G001082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082E2AtanArgument = N3.frac (1989881170641492998081) (716669961350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (0 : Int) * 716669961350000000000 ≤ (1989881170641492998081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1989881170641492998081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082E2AtanMagnitude = N3.frac (1989881170641492998081) (716669961350000000000) := rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1989881170641492998081 : Int) * 716669961350000000000 = (1989881170641492998081 : Int) * 716669961350000000000 := rfl
  have hBridge11 : q11EdgeS002G001082E2AtanArgument = q11EdgeS002G001082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082E2AtanMagnitude = q11EdgeS002G001082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G001082E2AtanMagnitude = N3.frac (1989881170641492998081) (716669961350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (1 : Int) * 716669961350000000000 < (1989881170641492998081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273211209291492998080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1989881170641492998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1989881170641492998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 716669961350000000000 * (1989881170641492998081 : Int) = (716669961350000000000 : Int) * 1 * (1989881170641492998081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082E2AtanMagnitude) = N3.frac (716669961350000000000) (1989881170641492998081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082E2AtanReduced = N3.frac (716669961350000000000) (1989881170641492998081) := rfl
  have hInt14 : (1989881170641492998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1989881170641492998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (716669961350000000000 : Int) * 1989881170641492998081 = (716669961350000000000 : Int) * 1989881170641492998081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082E2AtanMagnitude) = q11EdgeS002G001082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082E2AtanIndex_exact : atIdx q11EdgeS002G001082E2AtanReduced = q11EdgeS002G001082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G001082E2AtanReduced = N3.frac (716669961350000000000) (1989881170641492998081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1989881170641492998081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1989881170641492998080 rfl
  have hInt12 : (1 : Int) * 1989881170641492998081 ≤ (716669961350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3743478520158507001919 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G001082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1989881170641492998081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1989881170641492998080 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (716669961350000000000 : Int) * 8 < (3 : Int) * 1989881170641492998081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236283821124478994242 rfl
  have hBridge25 : q11EdgeS002G001082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G001082E2AtanIndex]
theorem q11EdgeS002G001082E2AtanRatio_exact : (q11EdgeS002G001082E2AtanReduced - (q11EdgeS002G001082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082E2AtanReduced * ((q11EdgeS002G001082E2AtanIndex : Rat) / 4)) = q11EdgeS002G001082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G001082E2AtanReduced = N3.frac (716669961350000000000) (1989881170641492998081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G001082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G001082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G001082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1989881170641492998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7959524682565971992324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((716669961350000000000 : Int) * 4 - (1 : Int) * 1989881170641492998081) * (7959524682565971992324 : Int) = (876798674758507001919 : Int) * 1989881170641492998081 * 4 := rfl
  have hBridge16 : (q11EdgeS002G001082E2AtanReduced - ((q11EdgeS002G001082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (876798674758507001919) (7959524682565971992324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1989881170641492998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1989881170641492998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (716669961350000000000 : Int) * (1 : Int) * (1989881170641492998081 : Int) = (179167490337500000000 : Int) * 1989881170641492998081 * 4 := rfl
  have hBridge22 : (q11EdgeS002G001082E2AtanReduced * ((q11EdgeS002G001082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (179167490337500000000) (1989881170641492998081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1989881170641492998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1989881170641492998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1989881170641492998081 + (179167490337500000000 : Int) * 1) * (1989881170641492998081 : Int) = (2169048660978992998081 : Int) * 1 * 1989881170641492998081 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082E2AtanReduced * ((q11EdgeS002G001082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2169048660978992998081) (1989881170641492998081) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7959524682565971992324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1989881170641492998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8676194643915971992324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2169048660978992998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (876798674758507001919 : Int) * 1989881170641492998081 * (8676194643915971992324 : Int) = (876798674758507001919 : Int) * 7959524682565971992324 * (2169048660978992998081 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082E2AtanReduced - ((q11EdgeS002G001082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082E2AtanReduced * ((q11EdgeS002G001082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (876798674758507001919) (8676194643915971992324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082E2AtanRatio = N3.frac (876798674758507001919) (8676194643915971992324) := rfl
  have hInt35 : (8676194643915971992324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8676194643915971992324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (876798674758507001919 : Int) * 8676194643915971992324 = (876798674758507001919 : Int) * 8676194643915971992324 := rfl
  have hBridge38 : ((q11EdgeS002G001082E2AtanReduced - ((q11EdgeS002G001082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082E2AtanReduced * ((q11EdgeS002G001082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082E2AtanDown_exact : rdn q11EdgeS002G001082E2AtanRatio = q11EdgeS002G001082E2AtanDown := by
  have hBridge1 : q11EdgeS002G001082E2AtanRatio = N3.frac (876798674758507001919) (8676194643915971992324) := rfl
  have hInt2 : 0 < (8676194643915971992324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (111114420282 : Int) * 8676194643915971992324 ≤ (876798674758507001919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3048991135823431786776 rfl
  have hInt4 : (876798674758507001919 : Int) * 1099511627776 < ((111114420282 : Int)+1) * 8676194643915971992324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5627203508092540205547 rfl
  have hBridge5 : (rdn q11EdgeS002G001082E2AtanRatio) = N3.frac (111114420282) 1099511627776 := root129_rdn_cert (111114420282 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082E2AtanDown = N3.frac (55557210141) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111114420282 : Int) * 549755813888 = (55557210141 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082E2AtanRatio) = q11EdgeS002G001082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082E2AtanUp_exact : rup q11EdgeS002G001082E2AtanRatio = q11EdgeS002G001082E2AtanUp := by
  have hBridge1 : q11EdgeS002G001082E2AtanRatio = N3.frac (876798674758507001919) (8676194643915971992324) := rfl
  have hInt2 : 0 < (8676194643915971992324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((111114420283 : Int)-1) * 8676194643915971992324 < (876798674758507001919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3048991135823431786775 rfl
  have hInt4 : (876798674758507001919 : Int) * 1099511627776 ≤ (111114420283 : Int) * 8676194643915971992324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5627203508092540205548 rfl
  have hBridge5 : (rup q11EdgeS002G001082E2AtanRatio) = N3.frac (111114420283) 1099511627776 := root129_rup_cert (111114420283 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082E2AtanUp = N3.frac (111114420283) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111114420283 : Int) * 1099511627776 = (111114420283 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082E2AtanRatio) = q11EdgeS002G001082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082E2AtanH0 : Rat := ((967580481071011053853234560157352503994341206330826332400543178929765520159714741356622691939880792383345644226842175013 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G001082E2AtanH1 : Rat := ((3192782781939689664239193729136656469128441914988206207775249975573053866197326433295198854049801 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G001082E2AtanH2 : Rat := ((2110353195259738685840768481505969428258687138009430904653729821482062613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G001082E2AtanH3 : Rat := ((996867855559921709946037670810754548083800443831 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G001082E2AtanH4 : Rat := ((3296766571552369131283055 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G001082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082E2AtanP1 : Rat := ((3086603598651233239881 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G001082E2AtanP2 : Rat := ((9527121775206743327131888116401904088894161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G001082E2AtanP3 : Rat := ((29406448356141659527796488516146436924264843639919243898533234841 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G001082E2AtanP4 : Rat := ((90766049319618488332551061944586193098500974183105357394382715732051197667259859893921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G001082E2AtanP5 : Rat := ((280158814465289746444186912168555445662995865939474778528276034597072706876224620480168444886018305806663401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G001082E2AtanP6 : Rat := ((864739204922426509912585639478230063196162081718607149484103248996951232291893159527794796076048524868454632949864839831656295281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G001082E2AtanH6_exact : hsum (-q11EdgeS002G001082E2AtanDown ^ 2) 6 0 = q11EdgeS002G001082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G001082E2AtanDown = N3.frac (55557210141) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55557210141 : Int) * (55557210141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3086603598651233239881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E2AtanDown ^ 2) = (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) := pow_two q11EdgeS002G001082E2AtanDown
  have hBridge8 : (q11EdgeS002G001082E2AtanDown ^ 2) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082E2AtanDown ^ 2)) = N3.frac (-3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082E2AtanH5_exact : hsum (-q11EdgeS002G001082E2AtanDown ^ 2) 5 1 = q11EdgeS002G001082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G001082E2AtanDown = N3.frac (55557210141) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55557210141 : Int) * (55557210141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3086603598651233239881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E2AtanDown ^ 2) = (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) := pow_two q11EdgeS002G001082E2AtanDown
  have hBridge8 : (q11EdgeS002G001082E2AtanDown ^ 2) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082E2AtanDown ^ 2)) = N3.frac (-3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3086603598651233239881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH6)) = q11EdgeS002G001082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082E2AtanDown ^ 2) 5 0 q11EdgeS002G001082E2AtanH6 q11EdgeS002G001082E2AtanH5 q11EdgeS002G001082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_77f87e49de5abfc3 : q11EdgeS002G001082E2AtanH4 = N3.frac (3296766571552369131283055) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E2AtanH4_exact : hsum (-q11EdgeS002G001082E2AtanDown ^ 2) 4 2 = q11EdgeS002G001082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G001082E2AtanDown = N3.frac (55557210141) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55557210141 : Int) * (55557210141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3086603598651233239881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E2AtanDown ^ 2) = (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) := pow_two q11EdgeS002G001082E2AtanDown
  have hBridge8 : (q11EdgeS002G001082E2AtanDown ^ 2) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082E2AtanDown ^ 2)) = N3.frac (-3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082E2AtanH4 = N3.frac (3296766571552369131283055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_77f87e49de5abfc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3086603598651233239881 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3086603598651233239881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH5) = N3.frac (-3086603598651233239881) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3086603598651233239881 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3296766571552369131283055 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH5)) = N3.frac (3296766571552369131283055) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3296766571552369131283055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3296766571552369131283055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH5)) = q11EdgeS002G001082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082E2AtanDown ^ 2) 4 1 q11EdgeS002G001082E2AtanH5 q11EdgeS002G001082E2AtanH4 q11EdgeS002G001082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e3ff5cb683aad4c0 : q11EdgeS002G001082E2AtanH3 = N3.frac (996867855559921709946037670810754548083800443831) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E2AtanH3_exact : hsum (-q11EdgeS002G001082E2AtanDown ^ 2) 3 3 = q11EdgeS002G001082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G001082E2AtanDown = N3.frac (55557210141) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55557210141 : Int) * (55557210141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3086603598651233239881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E2AtanDown ^ 2) = (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) := pow_two q11EdgeS002G001082E2AtanDown
  have hBridge8 : (q11EdgeS002G001082E2AtanDown ^ 2) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082E2AtanDown ^ 2)) = N3.frac (-3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082E2AtanH3 = N3.frac (996867855559921709946037670810754548083800443831) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e3ff5cb683aad4c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082E2AtanH4 = N3.frac (3296766571552369131283055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_77f87e49de5abfc3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3086603598651233239881 : Int) * (3296766571552369131283055 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1130645729296292331285093097384289704236168495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH4) = N3.frac (-1130645729296292331285093097384289704236168495) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1130645729296292331285093097384289704236168495 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (996867855559921709946037670810754548083800443831 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH4)) = N3.frac (996867855559921709946037670810754548083800443831) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (996867855559921709946037670810754548083800443831 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (996867855559921709946037670810754548083800443831 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH4)) = q11EdgeS002G001082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082E2AtanDown ^ 2) 3 2 q11EdgeS002G001082E2AtanH4 q11EdgeS002G001082E2AtanH3 q11EdgeS002G001082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_481fba703e7a946d : q11EdgeS002G001082E2AtanH2 = N3.frac (2110353195259738685840768481505969428258687138009430904653729821482062613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E2AtanH2_exact : hsum (-q11EdgeS002G001082E2AtanDown ^ 2) 2 4 = q11EdgeS002G001082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G001082E2AtanDown = N3.frac (55557210141) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55557210141 : Int) * (55557210141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3086603598651233239881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E2AtanDown ^ 2) = (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) := pow_two q11EdgeS002G001082E2AtanDown
  have hBridge8 : (q11EdgeS002G001082E2AtanDown ^ 2) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082E2AtanDown ^ 2)) = N3.frac (-3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082E2AtanH2 = N3.frac (2110353195259738685840768481505969428258687138009430904653729821482062613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_481fba703e7a946d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082E2AtanH3 = N3.frac (996867855559921709946037670810754548083800443831) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e3ff5cb683aad4c0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3086603598651233239881 : Int) * (996867855559921709946037670810754548083800443831 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3076935910350992137827264815070882219250885083809630867265527889624111 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH3) = N3.frac (-3076935910350992137827264815070882219250885083809630867265527889624111) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3076935910350992137827264815070882219250885083809630867265527889624111 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2110353195259738685840768481505969428258687138009430904653729821482062613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH3)) = N3.frac (2110353195259738685840768481505969428258687138009430904653729821482062613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2110353195259738685840768481505969428258687138009430904653729821482062613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2110353195259738685840768481505969428258687138009430904653729821482062613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH3)) = q11EdgeS002G001082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082E2AtanDown ^ 2) 2 3 q11EdgeS002G001082E2AtanH3 q11EdgeS002G001082E2AtanH2 q11EdgeS002G001082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4c26207692ba8a06 : q11EdgeS002G001082E2AtanH1 = N3.frac (3192782781939689664239193729136656469128441914988206207775249975573053866197326433295198854049801) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E2AtanH1_exact : hsum (-q11EdgeS002G001082E2AtanDown ^ 2) 1 5 = q11EdgeS002G001082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G001082E2AtanDown = N3.frac (55557210141) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55557210141 : Int) * (55557210141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3086603598651233239881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E2AtanDown ^ 2) = (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) := pow_two q11EdgeS002G001082E2AtanDown
  have hBridge8 : (q11EdgeS002G001082E2AtanDown ^ 2) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082E2AtanDown ^ 2)) = N3.frac (-3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082E2AtanH1 = N3.frac (3192782781939689664239193729136656469128441914988206207775249975573053866197326433295198854049801) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4c26207692ba8a06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082E2AtanH2 = N3.frac (2110353195259738685840768481505969428258687138009430904653729821482062613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_481fba703e7a946d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3086603598651233239881 : Int) * (2110353195259738685840768481505969428258687138009430904653729821482062613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-6513823766913838120898127885798838574427227695742874009306022480277089425821672962590490669053 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH2) = N3.frac (-6513823766913838120898127885798838574427227695742874009306022480277089425821672962590490669053) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-6513823766913838120898127885798838574427227695742874009306022480277089425821672962590490669053 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3192782781939689664239193729136656469128441914988206207775249975573053866197326433295198854049801 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH2)) = N3.frac (3192782781939689664239193729136656469128441914988206207775249975573053866197326433295198854049801) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3192782781939689664239193729136656469128441914988206207775249975573053866197326433295198854049801 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3192782781939689664239193729136656469128441914988206207775249975573053866197326433295198854049801 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH2)) = q11EdgeS002G001082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082E2AtanDown ^ 2) 1 4 q11EdgeS002G001082E2AtanH2 q11EdgeS002G001082E2AtanH1 q11EdgeS002G001082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f799a2233709b25d : q11EdgeS002G001082E2AtanH0 = N3.frac (967580481071011053853234560157352503994341206330826332400543178929765520159714741356622691939880792383345644226842175013) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E2AtanH0_exact : hsum (-q11EdgeS002G001082E2AtanDown ^ 2) 0 6 = q11EdgeS002G001082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G001082E2AtanDown = N3.frac (55557210141) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55557210141 : Int) * (55557210141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3086603598651233239881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E2AtanDown ^ 2) = (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) := pow_two q11EdgeS002G001082E2AtanDown
  have hBridge8 : (q11EdgeS002G001082E2AtanDown ^ 2) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082E2AtanDown ^ 2)) = N3.frac (-3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082E2AtanH0 = N3.frac (967580481071011053853234560157352503994341206330826332400543178929765520159714741356622691939880792383345644226842175013) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f799a2233709b25d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082E2AtanH1 = N3.frac (3192782781939689664239193729136656469128441914988206207775249975573053866197326433295198854049801) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4c26207692ba8a06
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3086603598651233239881 : Int) * (3192782781939689664239193729136656469128441914988206207775249975573053866197326433295198854049801 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3284951608148913937320987910186140162823569293442273497702770550849064289976528108624828580483529006129669454317771227 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH1) = N3.frac (-3284951608148913937320987910186140162823569293442273497702770550849064289976528108624828580483529006129669454317771227) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3284951608148913937320987910186140162823569293442273497702770550849064289976528108624828580483529006129669454317771227 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967580481071011053853234560157352503994341206330826332400543178929765520159714741356622691939880792383345644226842175013 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH1)) = N3.frac (967580481071011053853234560157352503994341206330826332400543178929765520159714741356622691939880792383345644226842175013) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967580481071011053853234560157352503994341206330826332400543178929765520159714741356622691939880792383345644226842175013 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967580481071011053853234560157352503994341206330826332400543178929765520159714741356622691939880792383345644226842175013 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082E2AtanDown ^ 2)) * q11EdgeS002G001082E2AtanH1)) = q11EdgeS002G001082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082E2AtanDown ^ 2) 0 5 q11EdgeS002G001082E2AtanH1 q11EdgeS002G001082E2AtanH0 q11EdgeS002G001082E2AtanH1_exact hBridge33
theorem q11EdgeS002G001082E2AtanP0_exact : (q11EdgeS002G001082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G001082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6697968771e9fb6b : q11EdgeS002G001082E2AtanP1 = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E2AtanP1_exact : (q11EdgeS002G001082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G001082E2AtanP1 = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6697968771e9fb6b
  have hBridge2 : q11EdgeS002G001082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082E2AtanDown = N3.frac (55557210141) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55557210141 : Int) * (55557210141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3086603598651233239881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E2AtanDown ^ 2) = (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) := pow_two q11EdgeS002G001082E2AtanDown
  have hBridge10 : (q11EdgeS002G001082E2AtanDown ^ 2) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3086603598651233239881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3086603598651233239881 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082E2AtanP0 * (q11EdgeS002G001082E2AtanDown ^ 2)) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3086603598651233239881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3086603598651233239881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082E2AtanP0 * (q11EdgeS002G001082E2AtanDown ^ 2)) = q11EdgeS002G001082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E2AtanDown ^ 2) 0 q11EdgeS002G001082E2AtanP0 q11EdgeS002G001082E2AtanP1 q11EdgeS002G001082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2e3367065f552692 : q11EdgeS002G001082E2AtanP2 = N3.frac (9527121775206743327131888116401904088894161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E2AtanP2_exact : (q11EdgeS002G001082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G001082E2AtanP2 = N3.frac (9527121775206743327131888116401904088894161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2e3367065f552692
  have hBridge2 : q11EdgeS002G001082E2AtanP1 = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6697968771e9fb6b
  have hBridge3 : q11EdgeS002G001082E2AtanDown = N3.frac (55557210141) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55557210141 : Int) * (55557210141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3086603598651233239881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E2AtanDown ^ 2) = (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) := pow_two q11EdgeS002G001082E2AtanDown
  have hBridge10 : (q11EdgeS002G001082E2AtanDown ^ 2) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3086603598651233239881 : Int) * (3086603598651233239881 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (9527121775206743327131888116401904088894161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082E2AtanP1 * (q11EdgeS002G001082E2AtanDown ^ 2)) = N3.frac (9527121775206743327131888116401904088894161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9527121775206743327131888116401904088894161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (9527121775206743327131888116401904088894161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082E2AtanP1 * (q11EdgeS002G001082E2AtanDown ^ 2)) = q11EdgeS002G001082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E2AtanDown ^ 2) 1 q11EdgeS002G001082E2AtanP1 q11EdgeS002G001082E2AtanP2 q11EdgeS002G001082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9231baa8b5831d38 : q11EdgeS002G001082E2AtanP3 = N3.frac (29406448356141659527796488516146436924264843639919243898533234841) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E2AtanP3_exact : (q11EdgeS002G001082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G001082E2AtanP3 = N3.frac (29406448356141659527796488516146436924264843639919243898533234841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9231baa8b5831d38
  have hBridge2 : q11EdgeS002G001082E2AtanP2 = N3.frac (9527121775206743327131888116401904088894161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2e3367065f552692
  have hBridge3 : q11EdgeS002G001082E2AtanDown = N3.frac (55557210141) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55557210141 : Int) * (55557210141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3086603598651233239881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E2AtanDown ^ 2) = (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) := pow_two q11EdgeS002G001082E2AtanDown
  have hBridge10 : (q11EdgeS002G001082E2AtanDown ^ 2) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9527121775206743327131888116401904088894161 : Int) * (3086603598651233239881 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (29406448356141659527796488516146436924264843639919243898533234841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082E2AtanP2 * (q11EdgeS002G001082E2AtanDown ^ 2)) = N3.frac (29406448356141659527796488516146436924264843639919243898533234841) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29406448356141659527796488516146436924264843639919243898533234841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (29406448356141659527796488516146436924264843639919243898533234841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082E2AtanP2 * (q11EdgeS002G001082E2AtanDown ^ 2)) = q11EdgeS002G001082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E2AtanDown ^ 2) 2 q11EdgeS002G001082E2AtanP2 q11EdgeS002G001082E2AtanP3 q11EdgeS002G001082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_560e36353d11711e : q11EdgeS002G001082E2AtanP4 = N3.frac (90766049319618488332551061944586193098500974183105357394382715732051197667259859893921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E2AtanP4_exact : (q11EdgeS002G001082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G001082E2AtanP4 = N3.frac (90766049319618488332551061944586193098500974183105357394382715732051197667259859893921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_560e36353d11711e
  have hBridge2 : q11EdgeS002G001082E2AtanP3 = N3.frac (29406448356141659527796488516146436924264843639919243898533234841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9231baa8b5831d38
  have hBridge3 : q11EdgeS002G001082E2AtanDown = N3.frac (55557210141) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55557210141 : Int) * (55557210141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3086603598651233239881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E2AtanDown ^ 2) = (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) := pow_two q11EdgeS002G001082E2AtanDown
  have hBridge10 : (q11EdgeS002G001082E2AtanDown ^ 2) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29406448356141659527796488516146436924264843639919243898533234841 : Int) * (3086603598651233239881 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (90766049319618488332551061944586193098500974183105357394382715732051197667259859893921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082E2AtanP3 * (q11EdgeS002G001082E2AtanDown ^ 2)) = N3.frac (90766049319618488332551061944586193098500974183105357394382715732051197667259859893921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90766049319618488332551061944586193098500974183105357394382715732051197667259859893921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (90766049319618488332551061944586193098500974183105357394382715732051197667259859893921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082E2AtanP3 * (q11EdgeS002G001082E2AtanDown ^ 2)) = q11EdgeS002G001082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E2AtanDown ^ 2) 3 q11EdgeS002G001082E2AtanP3 q11EdgeS002G001082E2AtanP4 q11EdgeS002G001082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5020ba9f96380e0d : q11EdgeS002G001082E2AtanP5 = N3.frac (280158814465289746444186912168555445662995865939474778528276034597072706876224620480168444886018305806663401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E2AtanP5_exact : (q11EdgeS002G001082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G001082E2AtanP5 = N3.frac (280158814465289746444186912168555445662995865939474778528276034597072706876224620480168444886018305806663401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5020ba9f96380e0d
  have hBridge2 : q11EdgeS002G001082E2AtanP4 = N3.frac (90766049319618488332551061944586193098500974183105357394382715732051197667259859893921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_560e36353d11711e
  have hBridge3 : q11EdgeS002G001082E2AtanDown = N3.frac (55557210141) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55557210141 : Int) * (55557210141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3086603598651233239881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E2AtanDown ^ 2) = (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) := pow_two q11EdgeS002G001082E2AtanDown
  have hBridge10 : (q11EdgeS002G001082E2AtanDown ^ 2) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90766049319618488332551061944586193098500974183105357394382715732051197667259859893921 : Int) * (3086603598651233239881 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (280158814465289746444186912168555445662995865939474778528276034597072706876224620480168444886018305806663401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082E2AtanP4 * (q11EdgeS002G001082E2AtanDown ^ 2)) = N3.frac (280158814465289746444186912168555445662995865939474778528276034597072706876224620480168444886018305806663401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (280158814465289746444186912168555445662995865939474778528276034597072706876224620480168444886018305806663401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (280158814465289746444186912168555445662995865939474778528276034597072706876224620480168444886018305806663401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082E2AtanP4 * (q11EdgeS002G001082E2AtanDown ^ 2)) = q11EdgeS002G001082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E2AtanDown ^ 2) 4 q11EdgeS002G001082E2AtanP4 q11EdgeS002G001082E2AtanP5 q11EdgeS002G001082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_363b93198b948812 : q11EdgeS002G001082E2AtanP6 = N3.frac (864739204922426509912585639478230063196162081718607149484103248996951232291893159527794796076048524868454632949864839831656295281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E2AtanP6_exact : (q11EdgeS002G001082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G001082E2AtanP6 = N3.frac (864739204922426509912585639478230063196162081718607149484103248996951232291893159527794796076048524868454632949864839831656295281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_363b93198b948812
  have hBridge2 : q11EdgeS002G001082E2AtanP5 = N3.frac (280158814465289746444186912168555445662995865939474778528276034597072706876224620480168444886018305806663401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5020ba9f96380e0d
  have hBridge3 : q11EdgeS002G001082E2AtanDown = N3.frac (55557210141) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55557210141 : Int) * (55557210141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3086603598651233239881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E2AtanDown ^ 2) = (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanDown) := pow_two q11EdgeS002G001082E2AtanDown
  have hBridge10 : (q11EdgeS002G001082E2AtanDown ^ 2) = N3.frac (3086603598651233239881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (280158814465289746444186912168555445662995865939474778528276034597072706876224620480168444886018305806663401 : Int) * (3086603598651233239881 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (864739204922426509912585639478230063196162081718607149484103248996951232291893159527794796076048524868454632949864839831656295281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082E2AtanP5 * (q11EdgeS002G001082E2AtanDown ^ 2)) = N3.frac (864739204922426509912585639478230063196162081718607149484103248996951232291893159527794796076048524868454632949864839831656295281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (864739204922426509912585639478230063196162081718607149484103248996951232291893159527794796076048524868454632949864839831656295281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (864739204922426509912585639478230063196162081718607149484103248996951232291893159527794796076048524868454632949864839831656295281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082E2AtanP5 * (q11EdgeS002G001082E2AtanDown ^ 2)) = q11EdgeS002G001082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E2AtanDown ^ 2) 5 q11EdgeS002G001082E2AtanP5 q11EdgeS002G001082E2AtanP6 q11EdgeS002G001082E2AtanP5_exact hBridge19
def q11EdgeS002G001082E2AtanSeries : QI := ⟨((211208086508626840524515416379591971034683271136901063183438582786439341832238063504695819446555118893617159685218978029354593984228040903121472302799347891 : Rat) / (5005 * 2 ^ 507)), ((211208086510571102717286587696116180966769277861819723124503933242751555069082366294835429886783700093366492052870919884085798835110145403773860511234170701 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G001082E2AtanShifted : QI := ⟨((69136071840769889968746261541485977550455281312560521171391857780641858494787631213086107429421610694930079132111670176560057812411362605435193209800621273160766889993283 : Rat) / (477313995361328125 * 2 ^ 507)), ((69136071840955309260906801286302698378253791522566274324507844564343399564801960584944115313531676404371280215442518520714939570292628690910645451212014900938950710320061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G001082E2AtanPositive : QI := ⟨((245010154537903427310992187264389012463345503371258684414204480829979207235663285354300214489255424174603828644120376097479358599462852203825462567161126160034965844206659 : Rat) / (477313995361328125 * 2 ^ 507)), ((245010154538088846604152685504842951922700166805911784598377858570739191864720819883465421448744237207481966178384522189836156119920927258746784704142109411362460533709757 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G001082E2AtanValue : QI := ⟨((336753369031 : Rat) / 274877906944), ((673506738063 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8abd30bcf19e8f2f : q11EdgeS002G001082E2AtanSeries.lo = N3.frac (211208086508626840524515416379591971034683271136901063183438582786439341832238063504695819446555118893617159685218978029354593984228040903121472302799347891) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81ce2ec341f8a01b : q11EdgeS002G001082E2AtanSeries.hi = N3.frac (211208086510571102717286587696116180966769277861819723124503933242751555069082366294835429886783700093366492052870919884085798835110145403773860511234170701) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E2AtanSeries_exact : atser q11EdgeS002G001082E2AtanRatio = q11EdgeS002G001082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082E2AtanRatio q11EdgeS002G001082E2AtanDown q11EdgeS002G001082E2AtanUp q11EdgeS002G001082E2AtanH0 q11EdgeS002G001082E2AtanP6 q11EdgeS002G001082E2AtanSeries
    q11EdgeS002G001082E2AtanDown_exact q11EdgeS002G001082E2AtanUp_exact q11EdgeS002G001082E2AtanH0_exact q11EdgeS002G001082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082E2AtanDown = N3.frac (55557210141) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G001082E2AtanUp = N3.frac (111114420283) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082E2AtanH0 = N3.frac (967580481071011053853234560157352503994341206330826332400543178929765520159714741356622691939880792383345644226842175013) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f799a2233709b25d
  have hBridge7 : q11EdgeS002G001082E2AtanP6 = N3.frac (864739204922426509912585639478230063196162081718607149484103248996951232291893159527794796076048524868454632949864839831656295281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_363b93198b948812
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (55557210141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55557210141 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (55557210141 : Int) * (967580481071011053853234560157352503994341206330826332400543178929765520159714741356622691939880792383345644226842175013 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (53756072115192033862258020231225739090626156274977158115353294374345146483369443768165350318153064120931126184947694190038740406833 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanH0) = N3.frac (53756072115192033862258020231225739090626156274977158115353294374345146483369443768165350318153064120931126184947694190038740406833) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (55557210141 : Int) * (864739204922426509912585639478230063196162081718607149484103248996951232291893159527794796076048524868454632949864839831656295281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (48042497725036511214842739913150893215732886878736671833713323943464467080769613314606131815923270113029798424720663624074635861012063644621 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanP6) = N3.frac (48042497725036511214842739913150893215732886878736671833713323943464467080769613314606131815923270113029798424720663624074635861012063644621) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (48042497725036511214842739913150893215732886878736671833713323943464467080769613314606131815923270113029798424720663624074635861012063644621 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (48042497725036511214842739913150893215732886878736671833713323943464467080769613314606131815923270113029798424720663624074635861012063644621 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanP6) / (13 : Rat)) = N3.frac (48042497725036511214842739913150893215732886878736671833713323943464467080769613314606131815923270113029798424720663624074635861012063644621) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((53756072115192033862258020231225739090626156274977158115353294374345146483369443768165350318153064120931126184947694190038740406833 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (48042497725036511214842739913150893215732886878736671833713323943464467080769613314606131815923270113029798424720663624074635861012063644621 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (211208086508626840524515416379591971034683271136901063183438582786439341832238063504695819446555118893617159685218978029354593984228040903121472302799347891 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanH0) - ((q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanP6) / (13 : Rat))) = N3.frac (211208086508626840524515416379591971034683271136901063183438582786439341832238063504695819446555118893617159685218978029354593984228040903121472302799347891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((53756072115192033862258020231225739090626156274977158115353294374345146483369443768165350318153064120931126184947694190038740406833 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (48042497725036511214842739913150893215732886878736671833713323943464467080769613314606131815923270113029798424720663624074635861012063644621 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (211208086508663833247763694493227399944416397324677177506335210023751301091674531144348012048807365615115420603206010974141628895218578372734451591805706061 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanH0) + ((q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanP6) / (13 : Rat))) = N3.frac (211208086508663833247763694493227399944416397324677177506335210023751301091674531144348012048807365615115420603206010974141628895218578372734451591805706061) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((111114420283 : Int) * 549755813888 - (55557210141 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G001082E2AtanUp - q11EdgeS002G001082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((211208086508663833247763694493227399944416397324677177506335210023751301091674531144348012048807365615115420603206010974141628895218578372734451591805706061 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (211208086510571102717286587696116180966769277861819723124503933242751555069082366294835429886783700093366492052870919884085798835110145403773860511234170701 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanH0) + ((q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G001082E2AtanUp - q11EdgeS002G001082E2AtanDown)) = N3.frac (211208086510571102717286587696116180966769277861819723124503933242751555069082366294835429886783700093366492052870919884085798835110145403773860511234170701) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082E2AtanSeries.lo = N3.frac (211208086508626840524515416379591971034683271136901063183438582786439341832238063504695819446555118893617159685218978029354593984228040903121472302799347891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8abd30bcf19e8f2f
  have hBridge52 : q11EdgeS002G001082E2AtanSeries.hi = N3.frac (211208086510571102717286587696116180966769277861819723124503933242751555069082366294835429886783700093366492052870919884085798835110145403773860511234170701) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81ce2ec341f8a01b
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (211208086508626840524515416379591971034683271136901063183438582786439341832238063504695819446555118893617159685218978029354593984228040903121472302799347891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (211208086508626840524515416379591971034683271136901063183438582786439341832238063504695819446555118893617159685218978029354593984228040903121472302799347891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanH0) - ((q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanP6) / (13 : Rat))) = q11EdgeS002G001082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (211208086510571102717286587696116180966769277861819723124503933242751555069082366294835429886783700093366492052870919884085798835110145403773860511234170701 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (211208086510571102717286587696116180966769277861819723124503933242751555069082366294835429886783700093366492052870919884085798835110145403773860511234170701 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanH0) + ((q11EdgeS002G001082E2AtanDown * q11EdgeS002G001082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G001082E2AtanUp - q11EdgeS002G001082E2AtanDown)) = q11EdgeS002G001082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8fbd2b6337489e86 : q11EdgeS002G001082E2AtanShifted.lo = N3.frac (69136071840769889968746261541485977550455281312560521171391857780641858494787631213086107429421610694930079132111670176560057812411362605435193209800621273160766889993283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5034f79daa04d4ad : q11EdgeS002G001082E2AtanShifted.hi = N3.frac (69136071840955309260906801286302698378253791522566274324507844564343399564801960584944115313531676404371280215442518520714939570292628690910645451212014900938950710320061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E2AtanShifted_exact : atanS q11EdgeS002G001082E2AtanReduced = q11EdgeS002G001082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082E2AtanReduced q11EdgeS002G001082E2AtanRatio q11EdgeS002G001082E2AtanIndex q11EdgeS002G001082E2AtanSeries q11EdgeS002G001082E2AtanShifted
    q11EdgeS002G001082E2AtanIndex_exact q11EdgeS002G001082E2AtanRatio_exact q11EdgeS002G001082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G001082E2AtanSeries.lo = N3.frac (211208086508626840524515416379591971034683271136901063183438582786439341832238063504695819446555118893617159685218978029354593984228040903121472302799347891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8abd30bcf19e8f2f
  have hBridge9 : q11EdgeS002G001082E2AtanSeries.hi = N3.frac (211208086510571102717286587696116180966769277861819723124503933242751555069082366294835429886783700093366492052870919884085798835110145403773860511234170701) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81ce2ec341f8a01b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (211208086508626840524515416379591971034683271136901063183438582786439341832238063504695819446555118893617159685218978029354593984228040903121472302799347891 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (69136071840769889968746261541485977550455281312560521171391857780641858494787631213086107429421610694930079132111670176560057812411362605435193209800621273160766889993283 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G001082E2AtanSeries.lo) = N3.frac (69136071840769889968746261541485977550455281312560521171391857780641858494787631213086107429421610694930079132111670176560057812411362605435193209800621273160766889993283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (211208086510571102717286587696116180966769277861819723124503933242751555069082366294835429886783700093366492052870919884085798835110145403773860511234170701 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (69136071840955309260906801286302698378253791522566274324507844564343399564801960584944115313531676404371280215442518520714939570292628690910645451212014900938950710320061 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G001082E2AtanSeries.hi) = N3.frac (69136071840955309260906801286302698378253791522566274324507844564343399564801960584944115313531676404371280215442518520714939570292628690910645451212014900938950710320061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G001082E2AtanShifted.lo = N3.frac (69136071840769889968746261541485977550455281312560521171391857780641858494787631213086107429421610694930079132111670176560057812411362605435193209800621273160766889993283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fbd2b6337489e86
  have hBridge21 : q11EdgeS002G001082E2AtanShifted.hi = N3.frac (69136071840955309260906801286302698378253791522566274324507844564343399564801960584944115313531676404371280215442518520714939570292628690910645451212014900938950710320061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5034f79daa04d4ad
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (69136071840769889968746261541485977550455281312560521171391857780641858494787631213086107429421610694930079132111670176560057812411362605435193209800621273160766889993283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (69136071840769889968746261541485977550455281312560521171391857780641858494787631213086107429421610694930079132111670176560057812411362605435193209800621273160766889993283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G001082E2AtanSeries.lo) = q11EdgeS002G001082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (69136071840955309260906801286302698378253791522566274324507844564343399564801960584944115313531676404371280215442518520714939570292628690910645451212014900938950710320061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (69136071840955309260906801286302698378253791522566274324507844564343399564801960584944115313531676404371280215442518520714939570292628690910645451212014900938950710320061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G001082E2AtanSeries.hi) = q11EdgeS002G001082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G001082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_49076719474b09ed : q11EdgeS002G001082E2AtanPositive.lo = N3.frac (245010154537903427310992187264389012463345503371258684414204480829979207235663285354300214489255424174603828644120376097479358599462852203825462567161126160034965844206659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef12e82d9d9fceba : q11EdgeS002G001082E2AtanPositive.hi = N3.frac (245010154538088846604152685504842951922700166805911784598377858570739191864720819883465421448744237207481966178384522189836156119920927258746784704142109411362460533709757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E2AtanPositive_exact : atanP q11EdgeS002G001082E2AtanMagnitude = q11EdgeS002G001082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082E2AtanMagnitude q11EdgeS002G001082E2AtanReduced q11EdgeS002G001082E2AtanShifted q11EdgeS002G001082E2AtanPositive
    q11EdgeS002G001082E2AtanReduced_exact q11EdgeS002G001082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082E2AtanMagnitude = N3.frac (1989881170641492998081) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (1 : Int) * 716669961350000000000 < (1989881170641492998081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273211209291492998080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082E2AtanShifted.lo = N3.frac (69136071840769889968746261541485977550455281312560521171391857780641858494787631213086107429421610694930079132111670176560057812411362605435193209800621273160766889993283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fbd2b6337489e86
  have hBridge24 : q11EdgeS002G001082E2AtanShifted.hi = N3.frac (69136071840955309260906801286302698378253791522566274324507844564343399564801960584944115313531676404371280215442518520714939570292628690910645451212014900938950710320061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5034f79daa04d4ad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (69136071840955309260906801286302698378253791522566274324507844564343399564801960584944115313531676404371280215442518520714939570292628690910645451212014900938950710320061 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (245010154537903427310992187264389012463345503371258684414204480829979207235663285354300214489255424174603828644120376097479358599462852203825462567161126160034965844206659 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082E2AtanShifted.hi) = N3.frac (245010154537903427310992187264389012463345503371258684414204480829979207235663285354300214489255424174603828644120376097479358599462852203825462567161126160034965844206659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (69136071840769889968746261541485977550455281312560521171391857780641858494787631213086107429421610694930079132111670176560057812411362605435193209800621273160766889993283 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (245010154538088846604152685504842951922700166805911784598377858570739191864720819883465421448744237207481966178384522189836156119920927258746784704142109411362460533709757 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082E2AtanShifted.lo) = N3.frac (245010154538088846604152685504842951922700166805911784598377858570739191864720819883465421448744237207481966178384522189836156119920927258746784704142109411362460533709757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082E2AtanPositive.lo = N3.frac (245010154537903427310992187264389012463345503371258684414204480829979207235663285354300214489255424174603828644120376097479358599462852203825462567161126160034965844206659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49076719474b09ed
  have hBridge46 : q11EdgeS002G001082E2AtanPositive.hi = N3.frac (245010154538088846604152685504842951922700166805911784598377858570739191864720819883465421448744237207481966178384522189836156119920927258746784704142109411362460533709757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef12e82d9d9fceba
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (245010154537903427310992187264389012463345503371258684414204480829979207235663285354300214489255424174603828644120376097479358599462852203825462567161126160034965844206659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (245010154537903427310992187264389012463345503371258684414204480829979207235663285354300214489255424174603828644120376097479358599462852203825462567161126160034965844206659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082E2AtanShifted.hi) = q11EdgeS002G001082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (245010154538088846604152685504842951922700166805911784598377858570739191864720819883465421448744237207481966178384522189836156119920927258746784704142109411362460533709757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (245010154538088846604152685504842951922700166805911784598377858570739191864720819883465421448744237207481966178384522189836156119920927258746784704142109411362460533709757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082E2AtanShifted.lo) = q11EdgeS002G001082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082E2AtanValue_exact : atanI q11EdgeS002G001082E2AtanArgument = q11EdgeS002G001082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082E2AtanArgument q11EdgeS002G001082E2AtanMagnitude q11EdgeS002G001082E2AtanPositive q11EdgeS002G001082E2AtanValue
    q11EdgeS002G001082E2AtanMagnitude_exact q11EdgeS002G001082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082E2AtanArgument = N3.frac (1989881170641492998081) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (0 : Int) * 716669961350000000000 ≤ (1989881170641492998081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1989881170641492998081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082E2AtanPositive.lo = N3.frac (245010154537903427310992187264389012463345503371258684414204480829979207235663285354300214489255424174603828644120376097479358599462852203825462567161126160034965844206659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49076719474b09ed
  have hBridge10 : q11EdgeS002G001082E2AtanPositive.hi = N3.frac (245010154538088846604152685504842951922700166805911784598377858570739191864720819883465421448744237207481966178384522189836156119920927258746784704142109411362460533709757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef12e82d9d9fceba
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1347013476124 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (245010154537903427310992187264389012463345503371258684414204480829979207235663285354300214489255424174603828644120376097479358599462852203825462567161126160034965844206659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16398988311843469928019903828729864547277295869046844112532476717149315856868980678179123623152475455425438472189207008267073608282358637363974252605572440225656428560384 rfl
  have hInt13 : (245010154537903427310992187264389012463345503371258684414204480829979207235663285354300214489255424174603828644120376097479358599462852203825462567161126160034965844206659 : Int) * 1099511627776 < ((1347013476124 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 183592710815600256383210741100739541664200895542641867696108554744290499218880484009208166563507074184957714043172586880906905505635566072498199582658427559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS002G001082E2AtanPositive.lo) = N3.frac (1347013476124) 1099511627776 := root129_rdn_cert (1347013476124 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1347013476126 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (245010154538088846604152685504842951922700166805911784598377858570739191864720819883465421448744237207481966178384522189836156119920927258746784704142109411362460533709757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20277958028374507601484087006063841867856293842634085051027488075498839700881966442260340078457332357016530318719487016391859294487936369525541441428171359772639003410431 rfl
  have hInt17 : (245010154538088846604152685504842951922700166805911784598377858570739191864720819883465421448744237207481966178384522189836156119920927258746784704142109411362460533709757 : Int) * 1099511627776 ≤ (1347013476126 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179713741099069218709746557923405564343621897569054626757613543385940975374867498245126950108202217283366622196642306872782119819429988340336632393835828640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS002G001082E2AtanPositive.hi) = N3.frac (1347013476126) 1099511627776 := root129_rup_cert (1347013476126 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082E2AtanValue.lo = N3.frac (336753369031) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G001082E2AtanValue.hi = N3.frac (673506738063) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1347013476124 : Int) * 274877906944 = (336753369031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082E2AtanPositive.lo) = q11EdgeS002G001082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1347013476126 : Int) * 549755813888 = (673506738063 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082E2AtanPositive.hi) = q11EdgeS002G001082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082E2 : EV := ⟨⟨((-155068181445 : Rat) / 274877906944), ((-620272725693 : Rat) / 1099511627776)⟩, ⟨((-950298125903 : Rat) / 1099511627776), ((-1900596251373 : Rat) / 2199023255552)⟩, ⟨((336753369031 : Rat) / 274877906944), ((673506738063 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G001082E2AtU_exact : edge q11EdgeS002G001082E2U q11EdgeS002G001082Y = q11EdgeS002G001082E2 := by
  refine q11Edge082_exact q11EdgeS002G001082E2U q11EdgeS002G001082Y q11EdgeS002G001082E2LogArgument q11EdgeS002G001082E2AtanArgument q11EdgeS002G001082E2LogValue q11EdgeS002G001082E2AtanValue q11EdgeS002G001082E2
    q11EdgeS002G001082E2LogArgument_exact q11EdgeS002G001082E2AtanArgument_exact q11EdgeS002G001082E2LogValue_exact q11EdgeS002G001082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082E2U = N3.frac (1989881170641492998081) (5019588331019675845000) := rfl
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
  have hInt17 : 0 < (5019588331019675845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5019588331019675844999 rfl
  have hInt18 : (0 : Int) * 5019588331019675845000 ≤ (1989881170641492998081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1989881170641492998081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082E2LogValue.lo = N3.frac (-950298125903) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G001082E2LogValue.hi = N3.frac (-1900596251373) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-950298125903 : Int) * (1099511627776 : Int) = (-950298125903 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E2LogValue.lo) = N3.frac (-950298125903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1900596251373 : Int) * (2199023255552 : Int) = (-1900596251373 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E2LogValue.hi) = N3.frac (-1900596251373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082E2AtanValue.lo = N3.frac (336753369031) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G001082E2AtanValue.hi = N3.frac (673506738063) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-950298125903 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2049809753679 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2049809753679) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1989881170641492998081 : Int) * (-2049809753679 : Int) * (5519095736604858902219818270720000 : Int) = (-4078877832243118928813217829689999 : Int) * 5019588331019675845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E2LogValue.lo) - (1 : Rat))) = N3.frac (-4078877832243118928813217829689999) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2155896772111273008679616512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (336753369031 : Int) * (2155896772111273008679616512 : Int) = (377095349949889151487265625 : Int) * 1003917666203935169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082E2AtanValue.lo) = N3.frac (377095349949889151487265625) (2155896772111273008679616512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2155896772111273008679616512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4078877832243118928813217829689999 : Int) * 2155896772111273008679616512 + (377095349949889151487265625 : Int) * 5519095736604858902219818270720000) * (5519095736604858902219818270720000 : Int) = (-3113513736371402701005817829689999 : Int) * 5519095736604858902219818270720000 * 2155896772111273008679616512 := rfl
  have hBridge57 : ((q11EdgeS002G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082E2AtanValue.lo)) = N3.frac (-3113513736371402701005817829689999) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1900596251373 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4099619506925 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4099619506925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441527658928388712177585461657600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1989881170641492998081 : Int) * (-4099619506925 : Int) * (441527658928388712177585461657600 : Int) = (-326310226544984772429546767648437 : Int) * 5019588331019675845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E2LogValue.hi) - (1 : Rat))) = N3.frac (-326310226544984772429546767648437) (441527658928388712177585461657600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (673506738063 : Int) * (4311793544222546017359233024 : Int) = (754190699900898099789140625 : Int) * 1003917666203935169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082E2AtanValue.hi) = N3.frac (754190699900898099789140625) (4311793544222546017359233024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441527658928388712177585461657600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441527658928388712177585461657600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-326310226544984772429546767648437 : Int) * 4311793544222546017359233024 + (754190699900898099789140625 : Int) * 441527658928388712177585461657600) * (441527658928388712177585461657600 : Int) = (-249081098875132807011138767648437 : Int) * 441527658928388712177585461657600 * 4311793544222546017359233024 := rfl
  have hBridge77 : ((q11EdgeS002G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082E2AtanValue.hi)) = N3.frac (-249081098875132807011138767648437) (441527658928388712177585461657600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5519095736604858902219818270720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-620272725780 : Int) * 5519095736604858902219818270720000 ≤ (-3113513736371402701005817829689999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4016034592875377147166021203787776 rfl
  have hInt80 : (-3113513736371402701005817829689999 : Int) * 1099511627776 < ((-620272725780 : Int)+1) * 5519095736604858902219818270720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1503061143729481755053797066932223 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082E2AtanValue.lo))) = N3.frac (-620272725780) 1099511627776 := root129_rdn_cert (-620272725780 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441527658928388712177585461657600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-620272725693 : Int)-1) * 441527658928388712177585461657600 < (-249081098875132807011138767648437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370366452936132693435265778188287 rfl
  have hInt84 : (-249081098875132807011138767648437 : Int) * 1099511627776 ≤ (-620272725693 : Int) * 441527658928388712177585461657600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71161205992256018742319683469312 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082E2AtanValue.hi))) = N3.frac (-620272725693) 1099511627776 := root129_rup_cert (-620272725693 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082E2.g.lo = N3.frac (-155068181445) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-620272725780 : Int) * 274877906944 = (-155068181445 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082E2AtanValue.lo))) = q11EdgeS002G001082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082E2.g.hi = N3.frac (-620272725693) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-620272725693 : Int) * 1099511627776 = (-620272725693 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082E2AtanValue.hi))) = q11EdgeS002G001082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082E2.l.lo = N3.frac (-950298125903) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-950298125903 : Int) * 1099511627776 = (-950298125903 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E2LogValue.lo) = q11EdgeS002G001082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082E2.l.hi = N3.frac (-1900596251373) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1900596251373 : Int) * 2199023255552 = (-1900596251373 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E2LogValue.hi) = q11EdgeS002G001082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082E2.a.lo = N3.frac (336753369031) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (336753369031 : Int) * 274877906944 = (336753369031 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G001082E2AtanValue.lo = q11EdgeS002G001082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082E2.a.hi = N3.frac (673506738063) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (673506738063 : Int) * 549755813888 = (673506738063 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G001082E2AtanValue.hi = q11EdgeS002G001082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082E2_exact : edge (q11EdgeS002G001082X - 2) q11EdgeS002G001082Y = q11EdgeS002G001082E2 := by
  rw [q11EdgeS002G001082E2U_exact]
  exact q11EdgeS002G001082E2AtU_exact

end Li2Lean.P0.Q11Data
end
