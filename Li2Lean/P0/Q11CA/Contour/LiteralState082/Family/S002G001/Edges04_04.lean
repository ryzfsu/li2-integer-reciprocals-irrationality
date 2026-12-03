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
def q11EdgeS002G001082P04U : Rat := ((8264366584416087804331 : Rat) / 5019588331019675845000)
def q11EdgeS002G001082P04LogArgument : Rat := ((68813370875114643842241722811520992542357561 : Rat) / 25196267012908894844929516528876464025000000)
def q11EdgeS002G001082P04AtanArgument : Rat := ((8264366584416087804331 : Rat) / 716669961350000000000)
theorem q11EdgeS002G001082P04U_exact : q11EdgeS002G001082X - pinnedEdge 4 = q11EdgeS002G001082P04U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029057832680844688081 : Int) * 32 - (24 : Int) * 5019588331019675845000) * (5019588331019675845000 : Int) = (8264366584416087804331 : Int) * 5019588331019675845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G001082X - pinnedEdge 4) = N3.frac (8264366584416087804331) (5019588331019675845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G001082P04U = N3.frac (8264366584416087804331) (5019588331019675845000) := rfl
  have hInt9 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8264366584416087804331 : Int) * 5019588331019675845000 = (8264366584416087804331 : Int) * 5019588331019675845000 := rfl
  have hBridge12 : (q11EdgeS002G001082X - pinnedEdge 4) = q11EdgeS002G001082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G001082P04LogArgument_exact : q11EdgeS002G001082P04U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082P04LogArgument := by
  have hBridge1 : q11EdgeS002G001082P04U = N3.frac (8264366584416087804331) (5019588331019675845000) := rfl
  have hInt2 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8264366584416087804331 : Int) * (8264366584416087804331 : Int) * (25196267012908894844929516528876464025000000 : Int) = (68299755041613233348419222811520992542357561 : Int) * 5019588331019675845000 * 5019588331019675845000 := rfl
  have hBridge6 : (q11EdgeS002G001082P04U * q11EdgeS002G001082P04U) = N3.frac (68299755041613233348419222811520992542357561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P04U ^ 2) = (q11EdgeS002G001082P04U * q11EdgeS002G001082P04U) := pow_two q11EdgeS002G001082P04U
  have hBridge8 : (q11EdgeS002G001082P04U ^ 2) = N3.frac (68299755041613233348419222811520992542357561) (25196267012908894844929516528876464025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68299755041613233348419222811520992542357561 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 25196267012908894844929516528876464025000000) * (25196267012908894844929516528876464025000000 : Int) = (68813370875114643842241722811520992542357561 : Int) * 25196267012908894844929516528876464025000000 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082P04U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (68813370875114643842241722811520992542357561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082P04LogArgument = N3.frac (68813370875114643842241722811520992542357561) (25196267012908894844929516528876464025000000) := rfl
  have hInt23 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68813370875114643842241722811520992542357561 : Int) * 25196267012908894844929516528876464025000000 = (68813370875114643842241722811520992542357561 : Int) * 25196267012908894844929516528876464025000000 := rfl
  have hBridge26 : ((q11EdgeS002G001082P04U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082P04AtanArgument_exact : q11EdgeS002G001082P04U / q11EdgeS002G001082Y = q11EdgeS002G001082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G001082P04U = N3.frac (8264366584416087804331) (5019588331019675845000) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8264366584416087804331 : Int) * 1003917666203935169 * (716669961350000000000 : Int) = (8264366584416087804331 : Int) * 5019588331019675845000 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082P04U / q11EdgeS002G001082Y) = N3.frac (8264366584416087804331) (716669961350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082P04AtanArgument = N3.frac (8264366584416087804331) (716669961350000000000) := rfl
  have hInt10 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8264366584416087804331 : Int) * 716669961350000000000 = (8264366584416087804331 : Int) * 716669961350000000000 := rfl
  have hBridge13 : (q11EdgeS002G001082P04U / q11EdgeS002G001082Y) = q11EdgeS002G001082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082P04LogK : Int := 2
def q11EdgeS002G001082P04LogDown : Rat := ((375358685995 : Rat) / 549755813888)
def q11EdgeS002G001082P04LogUp : Rat := ((750717371991 : Rat) / 1099511627776)
def q11EdgeS002G001082P04LogY : Rat := ((-174397127893 : Rat) / 925114499883)
theorem q11EdgeS002G001082P04LogK_exact : logRed q11EdgeS002G001082P04LogArgument = q11EdgeS002G001082P04LogK := by
  have hBridge1 : q11EdgeS002G001082P04LogArgument = N3.frac (68813370875114643842241722811520992542357561) (25196267012908894844929516528876464025000000) := rfl
  have hInt2 : (25196267012908894844929516528876464025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2837809198786960830305661231708012278059959 : Int) * 68813370875114643842241722811520992542357561 + (7750323362142930291376717701799232299482127 : Int) * 25196267012908894844929516528876464025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082P04LogArgument.num = (68813370875114643842241722811520992542357561 : Int) ∧ q11EdgeS002G001082P04LogArgument.den = (25196267012908894844929516528876464025000000 : Nat) := N3.canonical hInt2 (-2837809198786960830305661231708012278059959) (7750323362142930291376717701799232299482127) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68813370875114643842241722811520992542357561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68813370875114643842241722811520992542357561 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68813370875114643842241722811520992542357561 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25196267012908894844929516528876464025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25196267012908894844929516528876464025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25196267012908894844929516528876464025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50392534025817789689859033057752928050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68813370875114643842241722811520992542357561 : Int) * 1 * (50392534025817789689859033057752928050000000 : Int) = (68813370875114643842241722811520992542357561 : Int) * 25196267012908894844929516528876464025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G001082P04LogArgument / pow2z (1 : Int)) = N3.frac (68813370875114643842241722811520992542357561) (50392534025817789689859033057752928050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50392534025817789689859033057752928050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50392534025817789689859033057752928049999999 rfl
  have hInt41 : (4 : Int) * 50392534025817789689859033057752928050000000 < (68813370875114643842241722811520992542357561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4869976522072772767289036203551265427072682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G001082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G001082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68813370875114643842241722811520992542357561 : Int) - (Nat.log2 25196267012908894844929516528876464025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G001082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G001082P04LogDown_exact : rdn (q11EdgeS002G001082P04LogArgument / pow2z q11EdgeS002G001082P04LogK) = q11EdgeS002G001082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G001082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P04LogArgument = N3.frac (68813370875114643842241722811520992542357561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100785068051635579379718066115505856100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68813370875114643842241722811520992542357561 : Int) * 1 * (100785068051635579379718066115505856100000000 : Int) = (68813370875114643842241722811520992542357561 : Int) * 25196267012908894844929516528876464025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P04LogArgument / pow2z q11EdgeS002G001082P04LogK) = N3.frac (68813370875114643842241722811520992542357561) (100785068051635579379718066115505856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100785068051635579379718066115505856100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750717371990 : Int) * 100785068051635579379718066115505856100000000 ≤ (68813370875114643842241722811520992542357561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93719888474710696000413675795607884731214336 rfl
  have hInt18 : (68813370875114643842241722811520992542357561 : Int) * 1099511627776 < ((750717371990 : Int)+1) * 100785068051635579379718066115505856100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7065179576924883379304390319897971368785663 rfl
  have hBridge19 : (rdn (q11EdgeS002G001082P04LogArgument / pow2z q11EdgeS002G001082P04LogK)) = N3.frac (750717371990) 1099511627776 := root129_rdn_cert (750717371990 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P04LogDown = N3.frac (375358685995) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750717371990 : Int) * 549755813888 = (375358685995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G001082P04LogArgument / pow2z q11EdgeS002G001082P04LogK)) = q11EdgeS002G001082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P04LogUp_exact : rup (q11EdgeS002G001082P04LogArgument / pow2z q11EdgeS002G001082P04LogK) = q11EdgeS002G001082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G001082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P04LogArgument = N3.frac (68813370875114643842241722811520992542357561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100785068051635579379718066115505856100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68813370875114643842241722811520992542357561 : Int) * 1 * (100785068051635579379718066115505856100000000 : Int) = (68813370875114643842241722811520992542357561 : Int) * 25196267012908894844929516528876464025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P04LogArgument / pow2z q11EdgeS002G001082P04LogK) = N3.frac (68813370875114643842241722811520992542357561) (100785068051635579379718066115505856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100785068051635579379718066115505856100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750717371991 : Int)-1) * 100785068051635579379718066115505856100000000 < (68813370875114643842241722811520992542357561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93719888474710696000413675795607884731214335 rfl
  have hInt18 : (68813370875114643842241722811520992542357561 : Int) * 1099511627776 ≤ (750717371991 : Int) * 100785068051635579379718066115505856100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7065179576924883379304390319897971368785664 rfl
  have hBridge19 : (rup (q11EdgeS002G001082P04LogArgument / pow2z q11EdgeS002G001082P04LogK)) = N3.frac (750717371991) 1099511627776 := root129_rup_cert (750717371991 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P04LogUp = N3.frac (750717371991) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750717371991 : Int) * 1099511627776 = (750717371991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G001082P04LogArgument / pow2z q11EdgeS002G001082P04LogK)) = q11EdgeS002G001082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P04LogY_exact : logCoordinate q11EdgeS002G001082P04LogDown = q11EdgeS002G001082P04LogY := by
  have hBridge1 : q11EdgeS002G001082P04LogDown = N3.frac (375358685995) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((375358685995 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-174397127893 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082P04LogDown - (1 : Rat)) = N3.frac (-174397127893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((375358685995 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (925114499883 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082P04LogDown + (1 : Rat)) = N3.frac (925114499883) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-174397127893 : Int) * 549755813888 * (925114499883 : Int) = (-174397127893 : Int) * 549755813888 * (925114499883 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082P04LogDown - (1 : Rat)) / (q11EdgeS002G001082P04LogDown + (1 : Rat))) = N3.frac (-174397127893) (925114499883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082P04LogDown = ((q11EdgeS002G001082P04LogDown - (1 : Rat)) / (q11EdgeS002G001082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082P04LogDown = N3.frac (-174397127893) (925114499883) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082P04LogY = N3.frac (-174397127893) (925114499883) := rfl
  have hInt23 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-174397127893 : Int) * 925114499883 = (-174397127893 : Int) * 925114499883 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082P04LogDown = q11EdgeS002G001082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082P04LogH0 : Rat := ((25558958555184566566819967162757583555572018928324481840671487925611552423567026652503757055234162132364053754555799993204 : Rat) / 25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695)
def q11EdgeS002G001082P04LogH1 : Rat := ((10050898606766911079774738835704998320666049474670961980732362702869018997384124854841328282618941 : Rat) / 29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255)
def q11EdgeS002G001082P04LogH2 : Rat := ((7075511466487539144654938313671846307868212913382488917411551484882198944 : Rat) / 34477488106238174891553888443285340909802814609082581525159132794786097295)
def q11EdgeS002G001082P04LogH3 : Rat := ((1183742520250506379505335767271646815160415389953 : Rat) / 8057023624056139026477855809488126290475767275931)
def q11EdgeS002G001082P04LogH4 : Rat := ((1076437160087494651636180 : Rat) / 9414205216831505277150579)
def q11EdgeS002G001082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P04LogP1 : Rat := ((30414358217327398619449 : Rat) / 855836837893773207013689)
def q11EdgeS002G001082P04LogP2 : Rat := ((925033185771910656872453488180883111121063601 : Rat) / 732456693096012638770714164498920571861433388721)
def q11EdgeS002G001082P04LogP3 : Rat := ((28134290674982452962604807167667566649149330383828635698671924575849 : Rat) / 626863420113421361664616153514278925632778447437865118639256959905201769)
def q11EdgeS002G001082P04LogP4 : Rat := ((855686394779330172520181640065906946329615313809750915799710269813415618570141817487087201 : Rat) / 536492807261146448769620191157990373019603656157773098668860165082124806588360042585345490015841)
def q11EdgeS002G001082P04LogP5 : Rat := ((26025152532511977078677258762355111820705808069619046732120754525386332959626030149882823701547296692991677572249 : Rat) / 459150307719133106594346084144072324281985162245323265577769708903921876437496953421969877336921311772312485784913847449)
def q11EdgeS002G001082P04LogP6 : Rat := ((791538311784404608723877407913486912049864326383830064411553107814875500905671583970532609160713465817632796024609462750833858554070801 : Rat) / 392957747476295805361140755240267471102241852196271338488103395895875406442381020739980199808545256105316907990019829581228226084111184600729361)
theorem q11EdgeS002G001082P04LogH6_exact : hsum (q11EdgeS002G001082P04LogY ^ 2) 6 0 = q11EdgeS002G001082P04LogH6 := by
  have hBridge1 : q11EdgeS002G001082P04LogY = N3.frac (-174397127893) (925114499883) := rfl
  have hInt2 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174397127893 : Int) * (-174397127893 : Int) * (855836837893773207013689 : Int) = (30414358217327398619449 : Int) * 925114499883 * 925114499883 := rfl
  have hBridge6 : (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) = N3.frac (30414358217327398619449) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P04LogY ^ 2) = (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) := pow_two q11EdgeS002G001082P04LogY
  have hBridge8 : (q11EdgeS002G001082P04LogY ^ 2) = N3.frac (30414358217327398619449) (855836837893773207013689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082P04LogH5_exact : hsum (q11EdgeS002G001082P04LogY ^ 2) 5 1 = q11EdgeS002G001082P04LogH5 := by
  have hBridge1 : q11EdgeS002G001082P04LogY = N3.frac (-174397127893) (925114499883) := rfl
  have hInt2 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174397127893 : Int) * (-174397127893 : Int) * (855836837893773207013689 : Int) = (30414358217327398619449 : Int) * 925114499883 * 925114499883 := rfl
  have hBridge6 : (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) = N3.frac (30414358217327398619449) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P04LogY ^ 2) = (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) := pow_two q11EdgeS002G001082P04LogY
  have hBridge8 : (q11EdgeS002G001082P04LogY ^ 2) = N3.frac (30414358217327398619449) (855836837893773207013689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30414358217327398619449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 855836837893773207013689 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH6)) = q11EdgeS002G001082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P04LogY ^ 2) 5 0 q11EdgeS002G001082P04LogH6 q11EdgeS002G001082P04LogH5 q11EdgeS002G001082P04LogH6_exact hBridge32
theorem q11EdgeS002G001082P04LogH4_exact : hsum (q11EdgeS002G001082P04LogY ^ 2) 4 2 = q11EdgeS002G001082P04LogH4 := by
  have hBridge1 : q11EdgeS002G001082P04LogY = N3.frac (-174397127893) (925114499883) := rfl
  have hInt2 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174397127893 : Int) * (-174397127893 : Int) * (855836837893773207013689 : Int) = (30414358217327398619449 : Int) * 925114499883 * 925114499883 := rfl
  have hBridge6 : (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) = N3.frac (30414358217327398619449) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P04LogY ^ 2) = (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) := pow_two q11EdgeS002G001082P04LogY
  have hBridge8 : (q11EdgeS002G001082P04LogY ^ 2) = N3.frac (30414358217327398619449) (855836837893773207013689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P04LogH4 = N3.frac (1076437160087494651636180) (9414205216831505277150579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9414205216831505277150579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30414358217327398619449 : Int) * (1 : Int) * (9414205216831505277150579 : Int) = (30414358217327398619449 : Int) * 855836837893773207013689 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH5) = N3.frac (30414358217327398619449) (9414205216831505277150579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9414205216831505277150579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9414205216831505277150579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9414205216831505277150579 + (30414358217327398619449 : Int) * 9) * (9414205216831505277150579 : Int) = (1076437160087494651636180 : Int) * 9 * 9414205216831505277150579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH5)) = N3.frac (1076437160087494651636180) (9414205216831505277150579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9414205216831505277150579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9414205216831505277150579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1076437160087494651636180 : Int) * 9414205216831505277150579 = (1076437160087494651636180 : Int) * 9414205216831505277150579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH5)) = q11EdgeS002G001082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P04LogY ^ 2) 4 1 q11EdgeS002G001082P04LogH5 q11EdgeS002G001082P04LogH4 q11EdgeS002G001082P04LogH5_exact hBridge32
theorem q11EdgeS002G001082P04LogH3_exact : hsum (q11EdgeS002G001082P04LogY ^ 2) 3 3 = q11EdgeS002G001082P04LogH3 := by
  have hBridge1 : q11EdgeS002G001082P04LogY = N3.frac (-174397127893) (925114499883) := rfl
  have hInt2 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174397127893 : Int) * (-174397127893 : Int) * (855836837893773207013689 : Int) = (30414358217327398619449 : Int) * 925114499883 * 925114499883 := rfl
  have hBridge6 : (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) = N3.frac (30414358217327398619449) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P04LogY ^ 2) = (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) := pow_two q11EdgeS002G001082P04LogY
  have hBridge8 : (q11EdgeS002G001082P04LogY ^ 2) = N3.frac (30414358217327398619449) (855836837893773207013689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P04LogH3 = N3.frac (1183742520250506379505335767271646815160415389953) (8057023624056139026477855809488126290475767275931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P04LogH4 = N3.frac (1076437160087494651636180) (9414205216831505277150579) := rfl
  have hInt19 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9414205216831505277150579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8057023624056139026477855809488126290475767275931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30414358217327398619449 : Int) * (1076437160087494651636180 : Int) * (8057023624056139026477855809488126290475767275931 : Int) = (32739145385343661437070651630485916521020064820 : Int) * 855836837893773207013689 * 9414205216831505277150579 := rfl
  have hBridge23 : ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH4) = N3.frac (32739145385343661437070651630485916521020064820) (8057023624056139026477855809488126290475767275931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8057023624056139026477855809488126290475767275931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8057023624056139026477855809488126290475767275931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8057023624056139026477855809488126290475767275931 + (32739145385343661437070651630485916521020064820 : Int) * 7) * (8057023624056139026477855809488126290475767275931 : Int) = (1183742520250506379505335767271646815160415389953 : Int) * 7 * 8057023624056139026477855809488126290475767275931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH4)) = N3.frac (1183742520250506379505335767271646815160415389953) (8057023624056139026477855809488126290475767275931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8057023624056139026477855809488126290475767275931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8057023624056139026477855809488126290475767275931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1183742520250506379505335767271646815160415389953 : Int) * 8057023624056139026477855809488126290475767275931 = (1183742520250506379505335767271646815160415389953 : Int) * 8057023624056139026477855809488126290475767275931 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH4)) = q11EdgeS002G001082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P04LogY ^ 2) 3 2 q11EdgeS002G001082P04LogH4 q11EdgeS002G001082P04LogH3 q11EdgeS002G001082P04LogH4_exact hBridge32
theorem q11EdgeS002G001082P04LogH2_exact : hsum (q11EdgeS002G001082P04LogY ^ 2) 2 4 = q11EdgeS002G001082P04LogH2 := by
  have hBridge1 : q11EdgeS002G001082P04LogY = N3.frac (-174397127893) (925114499883) := rfl
  have hInt2 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174397127893 : Int) * (-174397127893 : Int) * (855836837893773207013689 : Int) = (30414358217327398619449 : Int) * 925114499883 * 925114499883 := rfl
  have hBridge6 : (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) = N3.frac (30414358217327398619449) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P04LogY ^ 2) = (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) := pow_two q11EdgeS002G001082P04LogY
  have hBridge8 : (q11EdgeS002G001082P04LogY ^ 2) = N3.frac (30414358217327398619449) (855836837893773207013689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P04LogH2 = N3.frac (7075511466487539144654938313671846307868212913382488917411551484882198944) (34477488106238174891553888443285340909802814609082581525159132794786097295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P04LogH3 = N3.frac (1183742520250506379505335767271646815160415389953) (8057023624056139026477855809488126290475767275931) := rfl
  have hInt19 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8057023624056139026477855809488126290475767275931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6895497621247634978310777688657068181960562921816516305031826558957219459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30414358217327398619449 : Int) * (1183742520250506379505335767271646815160415389953 : Int) * (6895497621247634978310777688657068181960562921816516305031826558957219459 : Int) = (36002769047980833268832125002955625181529998313194522475944985184995897 : Int) * 855836837893773207013689 * 8057023624056139026477855809488126290475767275931 := rfl
  have hBridge23 : ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH3) = N3.frac (36002769047980833268832125002955625181529998313194522475944985184995897) (6895497621247634978310777688657068181960562921816516305031826558957219459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6895497621247634978310777688657068181960562921816516305031826558957219459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34477488106238174891553888443285340909802814609082581525159132794786097295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6895497621247634978310777688657068181960562921816516305031826558957219459 + (36002769047980833268832125002955625181529998313194522475944985184995897 : Int) * 5) * (34477488106238174891553888443285340909802814609082581525159132794786097295 : Int) = (7075511466487539144654938313671846307868212913382488917411551484882198944 : Int) * 5 * 6895497621247634978310777688657068181960562921816516305031826558957219459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH3)) = N3.frac (7075511466487539144654938313671846307868212913382488917411551484882198944) (34477488106238174891553888443285340909802814609082581525159132794786097295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34477488106238174891553888443285340909802814609082581525159132794786097295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34477488106238174891553888443285340909802814609082581525159132794786097295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7075511466487539144654938313671846307868212913382488917411551484882198944 : Int) * 34477488106238174891553888443285340909802814609082581525159132794786097295 = (7075511466487539144654938313671846307868212913382488917411551484882198944 : Int) * 34477488106238174891553888443285340909802814609082581525159132794786097295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH3)) = q11EdgeS002G001082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P04LogY ^ 2) 2 3 q11EdgeS002G001082P04LogH3 q11EdgeS002G001082P04LogH2 q11EdgeS002G001082P04LogH3_exact hBridge32
theorem q11EdgeS002G001082P04LogH1_exact : hsum (q11EdgeS002G001082P04LogY ^ 2) 1 5 = q11EdgeS002G001082P04LogH1 := by
  have hBridge1 : q11EdgeS002G001082P04LogY = N3.frac (-174397127893) (925114499883) := rfl
  have hInt2 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174397127893 : Int) * (-174397127893 : Int) * (855836837893773207013689 : Int) = (30414358217327398619449 : Int) * 925114499883 * 925114499883 := rfl
  have hBridge6 : (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) = N3.frac (30414358217327398619449) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P04LogY ^ 2) = (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) := pow_two q11EdgeS002G001082P04LogY
  have hBridge8 : (q11EdgeS002G001082P04LogY ^ 2) = N3.frac (30414358217327398619449) (855836837893773207013689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P04LogH1 = N3.frac (10050898606766911079774738835704998320666049474670961980732362702869018997384124854841328282618941) (29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P04LogH2 = N3.frac (7075511466487539144654938313671846307868212913382488917411551484882198944) (34477488106238174891553888443285340909802814609082581525159132794786097295) := rfl
  have hInt19 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34477488106238174891553888443285340909802814609082581525159132794786097295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30414358217327398619449 : Int) * (7075511466487539144654938313671846307868212913382488917411551484882198944 : Int) * (29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255 : Int) = (215197140312559518998368664475174815306649111778455171803259676363397543264190740776660965661856 : Int) * 855836837893773207013689 * 34477488106238174891553888443285340909802814609082581525159132794786097295 := rfl
  have hBridge23 : ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH2) = N3.frac (215197140312559518998368664475174815306649111778455171803259676363397543264190740776660965661856) (29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255 + (215197140312559518998368664475174815306649111778455171803259676363397543264190740776660965661856 : Int) * 3) * (29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255 : Int) = (10050898606766911079774738835704998320666049474670961980732362702869018997384124854841328282618941 : Int) * 3 * 29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH2)) = N3.frac (10050898606766911079774738835704998320666049474670961980732362702869018997384124854841328282618941) (29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10050898606766911079774738835704998320666049474670961980732362702869018997384124854841328282618941 : Int) * 29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255 = (10050898606766911079774738835704998320666049474670961980732362702869018997384124854841328282618941 : Int) * 29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH2)) = q11EdgeS002G001082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P04LogY ^ 2) 1 4 q11EdgeS002G001082P04LogH2 q11EdgeS002G001082P04LogH1 q11EdgeS002G001082P04LogH2_exact hBridge32
theorem q11EdgeS002G001082P04LogH0_exact : hsum (q11EdgeS002G001082P04LogY ^ 2) 0 6 = q11EdgeS002G001082P04LogH0 := by
  have hBridge1 : q11EdgeS002G001082P04LogY = N3.frac (-174397127893) (925114499883) := rfl
  have hInt2 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174397127893 : Int) * (-174397127893 : Int) * (855836837893773207013689 : Int) = (30414358217327398619449 : Int) * 925114499883 * 925114499883 := rfl
  have hBridge6 : (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) = N3.frac (30414358217327398619449) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P04LogY ^ 2) = (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) := pow_two q11EdgeS002G001082P04LogY
  have hBridge8 : (q11EdgeS002G001082P04LogY ^ 2) = N3.frac (30414358217327398619449) (855836837893773207013689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P04LogH0 = N3.frac (25558958555184566566819967162757583555572018928324481840671487925611552423567026652503757055234162132364053754555799993204) (25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P04LogH1 = N3.frac (10050898606766911079774738835704998320666049474670961980732362702869018997384124854841328282618941) (29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255) := rfl
  have hInt19 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30414358217327398619449 : Int) * (10050898606766911079774738835704998320666049474670961980732362702869018997384124854841328282618941 : Int) * (25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695 : Int) = (305691630632245704130932534833605720062835004831702233894153935895849219504694214295413801703489984886867036385538383509 : Int) * 855836837893773207013689 * 29507104399363054682329110513689470516078201088677520426787309079516864362359802342194001950871255 := rfl
  have hBridge23 : ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH1) = N3.frac (305691630632245704130932534833605720062835004831702233894153935895849219504694214295413801703489984886867036385538383509) (25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695 + (305691630632245704130932534833605720062835004831702233894153935895849219504694214295413801703489984886867036385538383509 : Int) * 1) * (25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695 : Int) = (25558958555184566566819967162757583555572018928324481840671487925611552423567026652503757055234162132364053754555799993204 : Int) * 1 * 25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH1)) = N3.frac (25558958555184566566819967162757583555572018928324481840671487925611552423567026652503757055234162132364053754555799993204) (25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25558958555184566566819967162757583555572018928324481840671487925611552423567026652503757055234162132364053754555799993204 : Int) * 25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695 = (25558958555184566566819967162757583555572018928324481840671487925611552423567026652503757055234162132364053754555799993204 : Int) * 25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P04LogY ^ 2) * q11EdgeS002G001082P04LogH1)) = q11EdgeS002G001082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P04LogY ^ 2) 0 5 q11EdgeS002G001082P04LogH1 q11EdgeS002G001082P04LogH0 q11EdgeS002G001082P04LogH1_exact hBridge32
theorem q11EdgeS002G001082P04LogP0_exact : (q11EdgeS002G001082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P04LogP0 := by
  have hBridge1 : q11EdgeS002G001082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082P04LogP1_exact : (q11EdgeS002G001082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P04LogP1 := by
  have hBridge1 : q11EdgeS002G001082P04LogP1 = N3.frac (30414358217327398619449) (855836837893773207013689) := rfl
  have hBridge2 : q11EdgeS002G001082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P04LogY = N3.frac (-174397127893) (925114499883) := rfl
  have hInt4 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174397127893 : Int) * (-174397127893 : Int) * (855836837893773207013689 : Int) = (30414358217327398619449 : Int) * 925114499883 * 925114499883 := rfl
  have hBridge8 : (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) = N3.frac (30414358217327398619449) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P04LogY ^ 2) = (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) := pow_two q11EdgeS002G001082P04LogY
  have hBridge10 : (q11EdgeS002G001082P04LogY ^ 2) = N3.frac (30414358217327398619449) (855836837893773207013689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30414358217327398619449 : Int) * (855836837893773207013689 : Int) = (30414358217327398619449 : Int) * 1 * 855836837893773207013689 := rfl
  have hBridge15 : (q11EdgeS002G001082P04LogP0 * (q11EdgeS002G001082P04LogY ^ 2)) = N3.frac (30414358217327398619449) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30414358217327398619449 : Int) * 855836837893773207013689 = (30414358217327398619449 : Int) * 855836837893773207013689 := rfl
  have hBridge19 : (q11EdgeS002G001082P04LogP0 * (q11EdgeS002G001082P04LogY ^ 2)) = q11EdgeS002G001082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P04LogY ^ 2) 0 q11EdgeS002G001082P04LogP0 q11EdgeS002G001082P04LogP1 q11EdgeS002G001082P04LogP0_exact hBridge19
theorem q11EdgeS002G001082P04LogP2_exact : (q11EdgeS002G001082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P04LogP2 := by
  have hBridge1 : q11EdgeS002G001082P04LogP2 = N3.frac (925033185771910656872453488180883111121063601) (732456693096012638770714164498920571861433388721) := rfl
  have hBridge2 : q11EdgeS002G001082P04LogP1 = N3.frac (30414358217327398619449) (855836837893773207013689) := rfl
  have hBridge3 : q11EdgeS002G001082P04LogY = N3.frac (-174397127893) (925114499883) := rfl
  have hInt4 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174397127893 : Int) * (-174397127893 : Int) * (855836837893773207013689 : Int) = (30414358217327398619449 : Int) * 925114499883 * 925114499883 := rfl
  have hBridge8 : (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) = N3.frac (30414358217327398619449) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P04LogY ^ 2) = (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) := pow_two q11EdgeS002G001082P04LogY
  have hBridge10 : (q11EdgeS002G001082P04LogY ^ 2) = N3.frac (30414358217327398619449) (855836837893773207013689) := hBridge9.trans hBridge8
  have hInt11 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (732456693096012638770714164498920571861433388721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30414358217327398619449 : Int) * (30414358217327398619449 : Int) * (732456693096012638770714164498920571861433388721 : Int) = (925033185771910656872453488180883111121063601 : Int) * 855836837893773207013689 * 855836837893773207013689 := rfl
  have hBridge15 : (q11EdgeS002G001082P04LogP1 * (q11EdgeS002G001082P04LogY ^ 2)) = N3.frac (925033185771910656872453488180883111121063601) (732456693096012638770714164498920571861433388721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (732456693096012638770714164498920571861433388721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (732456693096012638770714164498920571861433388721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (925033185771910656872453488180883111121063601 : Int) * 732456693096012638770714164498920571861433388721 = (925033185771910656872453488180883111121063601 : Int) * 732456693096012638770714164498920571861433388721 := rfl
  have hBridge19 : (q11EdgeS002G001082P04LogP1 * (q11EdgeS002G001082P04LogY ^ 2)) = q11EdgeS002G001082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P04LogY ^ 2) 1 q11EdgeS002G001082P04LogP1 q11EdgeS002G001082P04LogP2 q11EdgeS002G001082P04LogP1_exact hBridge19
theorem q11EdgeS002G001082P04LogP3_exact : (q11EdgeS002G001082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P04LogP3 := by
  have hBridge1 : q11EdgeS002G001082P04LogP3 = N3.frac (28134290674982452962604807167667566649149330383828635698671924575849) (626863420113421361664616153514278925632778447437865118639256959905201769) := rfl
  have hBridge2 : q11EdgeS002G001082P04LogP2 = N3.frac (925033185771910656872453488180883111121063601) (732456693096012638770714164498920571861433388721) := rfl
  have hBridge3 : q11EdgeS002G001082P04LogY = N3.frac (-174397127893) (925114499883) := rfl
  have hInt4 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174397127893 : Int) * (-174397127893 : Int) * (855836837893773207013689 : Int) = (30414358217327398619449 : Int) * 925114499883 * 925114499883 := rfl
  have hBridge8 : (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) = N3.frac (30414358217327398619449) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P04LogY ^ 2) = (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) := pow_two q11EdgeS002G001082P04LogY
  have hBridge10 : (q11EdgeS002G001082P04LogY ^ 2) = N3.frac (30414358217327398619449) (855836837893773207013689) := hBridge9.trans hBridge8
  have hInt11 : (732456693096012638770714164498920571861433388721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (626863420113421361664616153514278925632778447437865118639256959905201769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (925033185771910656872453488180883111121063601 : Int) * (30414358217327398619449 : Int) * (626863420113421361664616153514278925632778447437865118639256959905201769 : Int) = (28134290674982452962604807167667566649149330383828635698671924575849 : Int) * 732456693096012638770714164498920571861433388721 * 855836837893773207013689 := rfl
  have hBridge15 : (q11EdgeS002G001082P04LogP2 * (q11EdgeS002G001082P04LogY ^ 2)) = N3.frac (28134290674982452962604807167667566649149330383828635698671924575849) (626863420113421361664616153514278925632778447437865118639256959905201769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (626863420113421361664616153514278925632778447437865118639256959905201769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (626863420113421361664616153514278925632778447437865118639256959905201769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28134290674982452962604807167667566649149330383828635698671924575849 : Int) * 626863420113421361664616153514278925632778447437865118639256959905201769 = (28134290674982452962604807167667566649149330383828635698671924575849 : Int) * 626863420113421361664616153514278925632778447437865118639256959905201769 := rfl
  have hBridge19 : (q11EdgeS002G001082P04LogP2 * (q11EdgeS002G001082P04LogY ^ 2)) = q11EdgeS002G001082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P04LogY ^ 2) 2 q11EdgeS002G001082P04LogP2 q11EdgeS002G001082P04LogP3 q11EdgeS002G001082P04LogP2_exact hBridge19
theorem q11EdgeS002G001082P04LogP4_exact : (q11EdgeS002G001082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P04LogP4 := by
  have hBridge1 : q11EdgeS002G001082P04LogP4 = N3.frac (855686394779330172520181640065906946329615313809750915799710269813415618570141817487087201) (536492807261146448769620191157990373019603656157773098668860165082124806588360042585345490015841) := rfl
  have hBridge2 : q11EdgeS002G001082P04LogP3 = N3.frac (28134290674982452962604807167667566649149330383828635698671924575849) (626863420113421361664616153514278925632778447437865118639256959905201769) := rfl
  have hBridge3 : q11EdgeS002G001082P04LogY = N3.frac (-174397127893) (925114499883) := rfl
  have hInt4 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174397127893 : Int) * (-174397127893 : Int) * (855836837893773207013689 : Int) = (30414358217327398619449 : Int) * 925114499883 * 925114499883 := rfl
  have hBridge8 : (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) = N3.frac (30414358217327398619449) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P04LogY ^ 2) = (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) := pow_two q11EdgeS002G001082P04LogY
  have hBridge10 : (q11EdgeS002G001082P04LogY ^ 2) = N3.frac (30414358217327398619449) (855836837893773207013689) := hBridge9.trans hBridge8
  have hInt11 : (626863420113421361664616153514278925632778447437865118639256959905201769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (536492807261146448769620191157990373019603656157773098668860165082124806588360042585345490015841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28134290674982452962604807167667566649149330383828635698671924575849 : Int) * (30414358217327398619449 : Int) * (536492807261146448769620191157990373019603656157773098668860165082124806588360042585345490015841 : Int) = (855686394779330172520181640065906946329615313809750915799710269813415618570141817487087201 : Int) * 626863420113421361664616153514278925632778447437865118639256959905201769 * 855836837893773207013689 := rfl
  have hBridge15 : (q11EdgeS002G001082P04LogP3 * (q11EdgeS002G001082P04LogY ^ 2)) = N3.frac (855686394779330172520181640065906946329615313809750915799710269813415618570141817487087201) (536492807261146448769620191157990373019603656157773098668860165082124806588360042585345490015841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (536492807261146448769620191157990373019603656157773098668860165082124806588360042585345490015841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (536492807261146448769620191157990373019603656157773098668860165082124806588360042585345490015841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (855686394779330172520181640065906946329615313809750915799710269813415618570141817487087201 : Int) * 536492807261146448769620191157990373019603656157773098668860165082124806588360042585345490015841 = (855686394779330172520181640065906946329615313809750915799710269813415618570141817487087201 : Int) * 536492807261146448769620191157990373019603656157773098668860165082124806588360042585345490015841 := rfl
  have hBridge19 : (q11EdgeS002G001082P04LogP3 * (q11EdgeS002G001082P04LogY ^ 2)) = q11EdgeS002G001082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P04LogY ^ 2) 3 q11EdgeS002G001082P04LogP3 q11EdgeS002G001082P04LogP4 q11EdgeS002G001082P04LogP3_exact hBridge19
theorem q11EdgeS002G001082P04LogP5_exact : (q11EdgeS002G001082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P04LogP5 := by
  have hBridge1 : q11EdgeS002G001082P04LogP5 = N3.frac (26025152532511977078677258762355111820705808069619046732120754525386332959626030149882823701547296692991677572249) (459150307719133106594346084144072324281985162245323265577769708903921876437496953421969877336921311772312485784913847449) := rfl
  have hBridge2 : q11EdgeS002G001082P04LogP4 = N3.frac (855686394779330172520181640065906946329615313809750915799710269813415618570141817487087201) (536492807261146448769620191157990373019603656157773098668860165082124806588360042585345490015841) := rfl
  have hBridge3 : q11EdgeS002G001082P04LogY = N3.frac (-174397127893) (925114499883) := rfl
  have hInt4 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174397127893 : Int) * (-174397127893 : Int) * (855836837893773207013689 : Int) = (30414358217327398619449 : Int) * 925114499883 * 925114499883 := rfl
  have hBridge8 : (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) = N3.frac (30414358217327398619449) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P04LogY ^ 2) = (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) := pow_two q11EdgeS002G001082P04LogY
  have hBridge10 : (q11EdgeS002G001082P04LogY ^ 2) = N3.frac (30414358217327398619449) (855836837893773207013689) := hBridge9.trans hBridge8
  have hInt11 : (536492807261146448769620191157990373019603656157773098668860165082124806588360042585345490015841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (459150307719133106594346084144072324281985162245323265577769708903921876437496953421969877336921311772312485784913847449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (855686394779330172520181640065906946329615313809750915799710269813415618570141817487087201 : Int) * (30414358217327398619449 : Int) * (459150307719133106594346084144072324281985162245323265577769708903921876437496953421969877336921311772312485784913847449 : Int) = (26025152532511977078677258762355111820705808069619046732120754525386332959626030149882823701547296692991677572249 : Int) * 536492807261146448769620191157990373019603656157773098668860165082124806588360042585345490015841 * 855836837893773207013689 := rfl
  have hBridge15 : (q11EdgeS002G001082P04LogP4 * (q11EdgeS002G001082P04LogY ^ 2)) = N3.frac (26025152532511977078677258762355111820705808069619046732120754525386332959626030149882823701547296692991677572249) (459150307719133106594346084144072324281985162245323265577769708903921876437496953421969877336921311772312485784913847449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (459150307719133106594346084144072324281985162245323265577769708903921876437496953421969877336921311772312485784913847449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (459150307719133106594346084144072324281985162245323265577769708903921876437496953421969877336921311772312485784913847449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26025152532511977078677258762355111820705808069619046732120754525386332959626030149882823701547296692991677572249 : Int) * 459150307719133106594346084144072324281985162245323265577769708903921876437496953421969877336921311772312485784913847449 = (26025152532511977078677258762355111820705808069619046732120754525386332959626030149882823701547296692991677572249 : Int) * 459150307719133106594346084144072324281985162245323265577769708903921876437496953421969877336921311772312485784913847449 := rfl
  have hBridge19 : (q11EdgeS002G001082P04LogP4 * (q11EdgeS002G001082P04LogY ^ 2)) = q11EdgeS002G001082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P04LogY ^ 2) 4 q11EdgeS002G001082P04LogP4 q11EdgeS002G001082P04LogP5 q11EdgeS002G001082P04LogP4_exact hBridge19
theorem q11EdgeS002G001082P04LogP6_exact : (q11EdgeS002G001082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P04LogP6 := by
  have hBridge1 : q11EdgeS002G001082P04LogP6 = N3.frac (791538311784404608723877407913486912049864326383830064411553107814875500905671583970532609160713465817632796024609462750833858554070801) (392957747476295805361140755240267471102241852196271338488103395895875406442381020739980199808545256105316907990019829581228226084111184600729361) := rfl
  have hBridge2 : q11EdgeS002G001082P04LogP5 = N3.frac (26025152532511977078677258762355111820705808069619046732120754525386332959626030149882823701547296692991677572249) (459150307719133106594346084144072324281985162245323265577769708903921876437496953421969877336921311772312485784913847449) := rfl
  have hBridge3 : q11EdgeS002G001082P04LogY = N3.frac (-174397127893) (925114499883) := rfl
  have hInt4 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174397127893 : Int) * (-174397127893 : Int) * (855836837893773207013689 : Int) = (30414358217327398619449 : Int) * 925114499883 * 925114499883 := rfl
  have hBridge8 : (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) = N3.frac (30414358217327398619449) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P04LogY ^ 2) = (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) := pow_two q11EdgeS002G001082P04LogY
  have hBridge10 : (q11EdgeS002G001082P04LogY ^ 2) = N3.frac (30414358217327398619449) (855836837893773207013689) := hBridge9.trans hBridge8
  have hInt11 : (459150307719133106594346084144072324281985162245323265577769708903921876437496953421969877336921311772312485784913847449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (392957747476295805361140755240267471102241852196271338488103395895875406442381020739980199808545256105316907990019829581228226084111184600729361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26025152532511977078677258762355111820705808069619046732120754525386332959626030149882823701547296692991677572249 : Int) * (30414358217327398619449 : Int) * (392957747476295805361140755240267471102241852196271338488103395895875406442381020739980199808545256105316907990019829581228226084111184600729361 : Int) = (791538311784404608723877407913486912049864326383830064411553107814875500905671583970532609160713465817632796024609462750833858554070801 : Int) * 459150307719133106594346084144072324281985162245323265577769708903921876437496953421969877336921311772312485784913847449 * 855836837893773207013689 := rfl
  have hBridge15 : (q11EdgeS002G001082P04LogP5 * (q11EdgeS002G001082P04LogY ^ 2)) = N3.frac (791538311784404608723877407913486912049864326383830064411553107814875500905671583970532609160713465817632796024609462750833858554070801) (392957747476295805361140755240267471102241852196271338488103395895875406442381020739980199808545256105316907990019829581228226084111184600729361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (392957747476295805361140755240267471102241852196271338488103395895875406442381020739980199808545256105316907990019829581228226084111184600729361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (392957747476295805361140755240267471102241852196271338488103395895875406442381020739980199808545256105316907990019829581228226084111184600729361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (791538311784404608723877407913486912049864326383830064411553107814875500905671583970532609160713465817632796024609462750833858554070801 : Int) * 392957747476295805361140755240267471102241852196271338488103395895875406442381020739980199808545256105316907990019829581228226084111184600729361 = (791538311784404608723877407913486912049864326383830064411553107814875500905671583970532609160713465817632796024609462750833858554070801 : Int) * 392957747476295805361140755240267471102241852196271338488103395895875406442381020739980199808545256105316907990019829581228226084111184600729361 := rfl
  have hBridge19 : (q11EdgeS002G001082P04LogP5 * (q11EdgeS002G001082P04LogY ^ 2)) = q11EdgeS002G001082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P04LogY ^ 2) 5 q11EdgeS002G001082P04LogP5 q11EdgeS002G001082P04LogP6 q11EdgeS002G001082P04LogP5_exact hBridge19
def q11EdgeS002G001082P04LogPositive : QI := ⟨((69042610855 : Rat) / 68719476736), ((552340887707 : Rat) / 549755813888)⟩
theorem q11EdgeS002G001082P04LogPositive_exact : logPos q11EdgeS002G001082P04LogArgument q11EdgeS002G001082P04LogK = q11EdgeS002G001082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082P04LogArgument q11EdgeS002G001082P04LogK q11EdgeS002G001082P04LogDown q11EdgeS002G001082P04LogUp q11EdgeS002G001082P04LogY q11EdgeS002G001082P04LogH0 q11EdgeS002G001082P04LogP6 q11EdgeS002G001082P04LogPositive
    q11EdgeS002G001082P04LogDown_exact q11EdgeS002G001082P04LogUp_exact q11EdgeS002G001082P04LogY_exact q11EdgeS002G001082P04LogH0_exact q11EdgeS002G001082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P04LogDown = N3.frac (375358685995) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G001082P04LogUp = N3.frac (750717371991) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082P04LogY = N3.frac (-174397127893) (925114499883) := rfl
  have hBridge7 : q11EdgeS002G001082P04LogH0 = N3.frac (25558958555184566566819967162757583555572018928324481840671487925611552423567026652503757055234162132364053754555799993204) (25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695) := rfl
  have hBridge8 : q11EdgeS002G001082P04LogP6 = N3.frac (791538311784404608723877407913486912049864326383830064411553107814875500905671583970532609160713465817632796024609462750833858554070801) (392957747476295805361140755240267471102241852196271338488103395895875406442381020739980199808545256105316907990019829581228226084111184600729361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (375358685995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375358685994 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (925114499883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925114499882 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-174397127893 : Int) * 1 < (0 : Int) * 925114499883 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174397127892 rfl
  have hBridge16 : q11EdgeS002G001082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G001082P04LogY) = N3.frac (174397127893) (925114499883) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-174397127893) (925114499883))
  have hInt18 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23362163401319125808553513384359959741841055524035486540485354731235899834977785367531599469548024837714195210931891637896264469165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-174397127893 : Int) * (25558958555184566566819967162757583555572018928324481840671487925611552423567026652503757055234162132364053754555799993204 : Int) * (23362163401319125808553513384359959741841055524035486540485354731235899834977785367531599469548024837714195210931891637896264469165685 : Int) = (-4457408963960409353773473743589494645896727057815221459770541528761483178251092854374437387824673238460591477069194682819726518839172 : Int) * 925114499883 * 25253266924552320862689034627923977835509183923492779606777333989715703204062332438208343253530672147477186718170261609695 := rfl
  have hBridge22 : (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogH0) = N3.frac (-4457408963960409353773473743589494645896727057815221459770541528761483178251092854374437387824673238460591477069194682819726518839172) (23362163401319125808553513384359959741841055524035486540485354731235899834977785367531599469548024837714195210931891637896264469165685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23362163401319125808553513384359959741841055524035486540485354731235899834977785367531599469548024837714195210931891637896264469165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23362163401319125808553513384359959741841055524035486540485354731235899834977785367531599469548024837714195210931891637896264469165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4457408963960409353773473743589494645896727057815221459770541528761483178251092854374437387824673238460591477069194682819726518839172 : Int) * (23362163401319125808553513384359959741841055524035486540485354731235899834977785367531599469548024837714195210931891637896264469165685 : Int) = (-8914817927920818707546947487178989291793454115630442919541083057522966356502185708748874775649346476921182954138389365639453037678344 : Int) * 1 * 23362163401319125808553513384359959741841055524035486540485354731235899834977785367531599469548024837714195210931891637896264469165685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogH0)) = N3.frac (-8914817927920818707546947487178989291793454115630442919541083057522966356502185708748874775649346476921182954138389365639453037678344) (23362163401319125808553513384359959741841055524035486540485354731235899834977785367531599469548024837714195210931891637896264469165685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (392957747476295805361140755240267471102241852196271338488103395895875406442381020739980199808545256105316907990019829581228226084111184600729361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363530910031683599374042439986468953031903625854665164462788782439406731373422674257597833129204756951642403712411121398290839698685774034470433838549164763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174397127893 : Int) * (791538311784404608723877407913486912049864326383830064411553107814875500905671583970532609160713465817632796024609462750833858554070801 : Int) * (363530910031683599374042439986468953031903625854665164462788782439406731373422674257597833129204756951642403712411121398290839698685774034470433838549164763 : Int) = (138042008192474119590476671830741707280341831721659105950360055130352460499318844558764864183127929689324990542814998450735192022648957537773952293 : Int) * 925114499883 * 392957747476295805361140755240267471102241852196271338488103395895875406442381020739980199808545256105316907990019829581228226084111184600729361 := rfl
  have hBridge32 : ((-q11EdgeS002G001082P04LogY) * q11EdgeS002G001082P04LogP6) = N3.frac (138042008192474119590476671830741707280341831721659105950360055130352460499318844558764864183127929689324990542814998450735192022648957537773952293) (363530910031683599374042439986468953031903625854665164462788782439406731373422674257597833129204756951642403712411121398290839698685774034470433838549164763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (925114499883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-174397127893 : Int) * (-174397127893 : Int) * (855836837893773207013689 : Int) = (30414358217327398619449 : Int) * 925114499883 * 925114499883 := rfl
  have hBridge37 : (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) = N3.frac (30414358217327398619449) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G001082P04LogY ^ 2) = (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogY) := pow_two q11EdgeS002G001082P04LogY
  have hBridge39 : (q11EdgeS002G001082P04LogY ^ 2) = N3.frac (30414358217327398619449) (855836837893773207013689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 855836837893773207013689 - (30414358217327398619449 : Int) * 1) * (855836837893773207013689 : Int) = (825422479676445808394240 : Int) * 1 * 855836837893773207013689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G001082P04LogY ^ 2)) = N3.frac (825422479676445808394240) (855836837893773207013689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (363530910031683599374042439986468953031903625854665164462788782439406731373422674257597833129204756951642403712411121398290839698685774034470433838549164763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (855836837893773207013689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (350611906278602585506413891720632084177035794939876911352200385614520106957118033813071177834937228056473937009519833826558239180024177686978385091315630080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (825422479676445808394240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (138042008192474119590476671830741707280341831721659105950360055130352460499318844558764864183127929689324990542814998450735192022648957537773952293 : Int) * 855836837893773207013689 * (350611906278602585506413891720632084177035794939876911352200385614520106957118033813071177834937228056473937009519833826558239180024177686978385091315630080 : Int) = (138042008192474119590476671830741707280341831721659105950360055130352460499318844558764864183127929689324990542814998450735192022648957537773952293 : Int) * 363530910031683599374042439986468953031903625854665164462788782439406731373422674257597833129204756951642403712411121398290839698685774034470433838549164763 * (825422479676445808394240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G001082P04LogY) * q11EdgeS002G001082P04LogP6) / ((1 : Rat) - (q11EdgeS002G001082P04LogY ^ 2))) = N3.frac (138042008192474119590476671830741707280341831721659105950360055130352460499318844558764864183127929689324990542814998450735192022648957537773952293) (350611906278602585506413891720632084177035794939876911352200385614520106957118033813071177834937228056473937009519833826558239180024177686978385091315630080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (350611906278602585506413891720632084177035794939876911352200385614520106957118033813071177834937228056473937009519833826558239180024177686978385091315630080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (175305953139301292753206945860316042088517897469938455676100192807260053478559016906535588917468614028236968504759916913279119590012088843489192545657815040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (138042008192474119590476671830741707280341831721659105950360055130352460499318844558764864183127929689324990542814998450735192022648957537773952293 : Int) * (175305953139301292753206945860316042088517897469938455676100192807260053478559016906535588917468614028236968504759916913279119590012088843489192545657815040 : Int) = (138042008192474119590476671830741707280341831721659105950360055130352460499318844558764864183127929689324990542814998450735192022648957537773952293 : Int) * 1 * 350611906278602585506413891720632084177035794939876911352200385614520106957118033813071177834937228056473937009519833826558239180024177686978385091315630080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G001082P04LogY) * q11EdgeS002G001082P04LogP6) / ((1 : Rat) - (q11EdgeS002G001082P04LogY ^ 2)))) = N3.frac (138042008192474119590476671830741707280341831721659105950360055130352460499318844558764864183127929689324990542814998450735192022648957537773952293) (175305953139301292753206945860316042088517897469938455676100192807260053478559016906535588917468614028236968504759916913279119590012088843489192545657815040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G001082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G001082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G001082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G001082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((750717371991 : Int) * 549755813888 - (375358685995 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G001082P04LogUp - q11EdgeS002G001082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750717371990 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (375358685995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (750717371990 : Int) = (1 : Int) * 1099511627776 * (375358685995 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G001082P04LogUp - q11EdgeS002G001082P04LogDown) / q11EdgeS002G001082P04LogDown) = N3.frac (1) (750717371990) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (23362163401319125808553513384359959741841055524035486540485354731235899834977785367531599469548024837714195210931891637896264469165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (175305953139301292753206945860316042088517897469938455676100192807260053478559016906535588917468614028236968504759916913279119590012088843489192545657815040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1928365484532314220285276404463476462973696872169323012437102120879860588264149185971891478092154754310606653552359086046070315490132977278381118002235965440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8914817927920818707546947487178989291793454115630442919541083057522966356502185708748874775649346476921182954138389365639453037678344 : Int) * 175305953139301292753206945860316042088517897469938455676100192807260053478559016906535588917468614028236968504759916913279119590012088843489192545657815040 - (138042008192474119590476671830741707280341831721659105950360055130352460499318844558764864183127929689324990542814998450735192022648957537773952293 : Int) * 23362163401319125808553513384359959741841055524035486540485354731235899834977785367531599469548024837714195210931891637896264469165685) * (1928365484532314220285276404463476462973696872169323012437102120879860588264149185971891478092154754310606653552359086046070315490132977278381118002235965440 : Int) = (-735849113511305761440499234925415011748986468239004990865331171487810528839751259173773242914929442437636868124810292975238148224351610184624114591139709079 : Int) * 23362163401319125808553513384359959741841055524035486540485354731235899834977785367531599469548024837714195210931891637896264469165685 * 175305953139301292753206945860316042088517897469938455676100192807260053478559016906535588917468614028236968504759916913279119590012088843489192545657815040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P04LogY) * q11EdgeS002G001082P04LogP6) / ((1 : Rat) - (q11EdgeS002G001082P04LogY ^ 2))))) = N3.frac (-735849113511305761440499234925415011748986468239004990865331171487810528839751259173773242914929442437636868124810292975238148224351610184624114591139709079) (1928365484532314220285276404463476462973696872169323012437102120879860588264149185971891478092154754310606653552359086046070315490132977278381118002235965440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G001082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1928365484532314220285276404463476462973696872169323012437102120879860588264149185971891478092154754310606653552359086046070315490132977278381118002235965440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (183903263524276182201888695188853880212182700364048291438780033195482310129561346623601100739684558325825372081027897457701713131917283752287017631744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-735849113511305761440499234925415011748986468239004990865331171487810528839751259173773242914929442437636868124810292975238148224351610184624114591139709079 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1928365484532314220285276404463476462973696872169323012437102120879860588264149185971891478092154754310606653552359086046070315490132977278381118002235965440) * (183903263524276182201888695188853880212182700364048291438780033195482310129561346623601100739684558325825372081027897457701713131917283752287017631744000000000000000000000 : Int) = (184768017184645375795344988140945207927469202982862028535162610422229939929096402578014024870953288349195190940732916546048459205222769900753633038624913075337575104932121 : Int) * 1928365484532314220285276404463476462973696872169323012437102120879860588264149185971891478092154754310606653552359086046070315490132977278381118002235965440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P04LogY) * q11EdgeS002G001082P04LogP6) / ((1 : Rat) - (q11EdgeS002G001082P04LogY ^ 2))))) + ((q11EdgeS002G001082P04LogK : Rat) * L2.lo)) = N3.frac (184768017184645375795344988140945207927469202982862028535162610422229939929096402578014024870953288349195190940732916546048459205222769900753633038624913075337575104932121) (183903263524276182201888695188853880212182700364048291438780033195482310129561346623601100739684558325825372081027897457701713131917283752287017631744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (23362163401319125808553513384359959741841055524035486540485354731235899834977785367531599469548024837714195210931891637896264469165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (175305953139301292753206945860316042088517897469938455676100192807260053478559016906535588917468614028236968504759916913279119590012088843489192545657815040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (642788494844104740095092134821158820991232290723107670812367373626620196088049728657297159364051584770202217850786362015356771830044325759460372667411988480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8914817927920818707546947487178989291793454115630442919541083057522966356502185708748874775649346476921182954138389365639453037678344 : Int) * 175305953139301292753206945860316042088517897469938455676100192807260053478559016906535588917468614028236968504759916913279119590012088843489192545657815040 + (138042008192474119590476671830741707280341831721659105950360055130352460499318844558764864183127929689324990542814998450735192022648957537773952293 : Int) * 23362163401319125808553513384359959741841055524035486540485354731235899834977785367531599469548024837714195210931891637896264469165685) * (642788494844104740095092134821158820991232290723107670812367373626620196088049728657297159364051584770202217850786362015356771830044325759460372667411988480 : Int) = (-245283036824793860402022867978309410490889636023828230996276946859963105323999042729586220874034143469607471653220167011102727436059128562115682920037586211 : Int) * 23362163401319125808553513384359959741841055524035486540485354731235899834977785367531599469548024837714195210931891637896264469165685 * 175305953139301292753206945860316042088517897469938455676100192807260053478559016906535588917468614028236968504759916913279119590012088843489192545657815040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P04LogY) * q11EdgeS002G001082P04LogP6) / ((1 : Rat) - (q11EdgeS002G001082P04LogY ^ 2))))) = N3.frac (-245283036824793860402022867978309410490889636023828230996276946859963105323999042729586220874034143469607471653220167011102727436059128562115682920037586211) (642788494844104740095092134821158820991232290723107670812367373626620196088049728657297159364051584770202217850786362015356771830044325759460372667411988480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (642788494844104740095092134821158820991232290723107670812367373626620196088049728657297159364051584770202217850786362015356771830044325759460372667411988480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750717371990 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (642788494844104740095092134821158820991232290723107670812367373626620196088049728657297159364051584770202217850786362015356771830044325759460372667411988480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-245283036824793860402022867978309410490889636023828230996276946859963105323999042729586220874034143469607471653220167011102727436059128562115682920037586211 : Int) * 750717371990 + (1 : Int) * 642788494844104740095092134821158820991232290723107670812367373626620196088049728657297159364051584770202217850786362015356771830044325759460372667411988480) * (642788494844104740095092134821158820991232290723107670812367373626620196088049728657297159364051584770202217850786362015356771830044325759460372667411988480 : Int) = (-245283036823937628058364425152862610302714921954639248073133671710012532280478043822259403721692336024544818088809473244054942507903989744958277757537850659 : Int) * 642788494844104740095092134821158820991232290723107670812367373626620196088049728657297159364051584770202217850786362015356771830044325759460372667411988480 * 750717371990 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P04LogY) * q11EdgeS002G001082P04LogP6) / ((1 : Rat) - (q11EdgeS002G001082P04LogY ^ 2))))) + ((q11EdgeS002G001082P04LogUp - q11EdgeS002G001082P04LogDown) / q11EdgeS002G001082P04LogDown)) = N3.frac (-245283036823937628058364425152862610302714921954639248073133671710012532280478043822259403721692336024544818088809473244054942507903989744958277757537850659) (642788494844104740095092134821158820991232290723107670812367373626620196088049728657297159364051584770202217850786362015356771830044325759460372667411988480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G001082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (642788494844104740095092134821158820991232290723107670812367373626620196088049728657297159364051584770202217850786362015356771830044325759460372667411988480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (61301087841425394067296231729617960070727566788016097146260011065160770043187115541200366913228186108608457360342632485900571043972427917429005877248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-245283036823937628058364425152862610302714921954639248073133671710012532280478043822259403721692336024544818088809473244054942507903989744958277757537850659 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 642788494844104740095092134821158820991232290723107670812367373626620196088049728657297159364051584770202217850786362015356771830044325759460372667411988480) * (61301087841425394067296231729617960070727566788016097146260011065160770043187115541200366913228186108608457360342632485900571043972427917429005877248000000000000000000000 : Int) = (61589339158171334996829330230861963677690878710860873664370989607592054778229815999513978778750988183860879331374669702961846211862598127885431833922004432214371165221453 : Int) * 642788494844104740095092134821158820991232290723107670812367373626620196088049728657297159364051584770202217850786362015356771830044325759460372667411988480 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P04LogY) * q11EdgeS002G001082P04LogP6) / ((1 : Rat) - (q11EdgeS002G001082P04LogY ^ 2))))) + ((q11EdgeS002G001082P04LogUp - q11EdgeS002G001082P04LogDown) / q11EdgeS002G001082P04LogDown)) + ((q11EdgeS002G001082P04LogK : Rat) * L2.hi)) = N3.frac (61589339158171334996829330230861963677690878710860873664370989607592054778229815999513978778750988183860879331374669702961846211862598127885431833922004432214371165221453) (61301087841425394067296231729617960070727566788016097146260011065160770043187115541200366913228186108608457360342632485900571043972427917429005877248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (183903263524276182201888695188853880212182700364048291438780033195482310129561346623601100739684558325825372081027897457701713131917283752287017631744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1104681773680 : Int) * 183903263524276182201888695188853880212182700364048291438780033195482310129561346623601100739684558325825372081027897457701713131917283752287017631744000000000000000000000 ≤ (184768017184645375795344988140945207927469202982862028535162610422229939929096402578014024870953288349195190940732916546048459205222769900753633038624913075337575104932121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95517201089746907170094724414202533427135334152916432444707390215824634849060001304100558603316910380527372874613802370286139752856637571856264473003324320570366698192896 rfl
  have hInt115 : (184768017184645375795344988140945207927469202982862028535162610422229939929096402578014024870953288349195190940732916546048459205222769900753633038624913075337575104932121 : Int) * 1099511627776 < ((1104681773680 : Int)+1) * 183903263524276182201888695188853880212182700364048291438780033195482310129561346623601100739684558325825372081027897457701713131917283752287017631744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88386062434529275031793970774651346785047366211131858994072642979657675280501345319500542136367647945297999206414095087415573379060646180430753158740675679429633301807103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P04LogY) * q11EdgeS002G001082P04LogP6) / ((1 : Rat) - (q11EdgeS002G001082P04LogY ^ 2))))) + ((q11EdgeS002G001082P04LogK : Rat) * L2.lo))) = N3.frac (1104681773680) 1099511627776 := root129_rdn_cert (1104681773680 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (61301087841425394067296231729617960070727566788016097146260011065160770043187115541200366913228186108608457360342632485900571043972427917429005877248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1104681775414 : Int)-1) * 61301087841425394067296231729617960070727566788016097146260011065160770043187115541200366913228186108608457360342632485900571043972427917429005877248000000000000000000000 < (61589339158171334996829330230861963677690878710860873664370989607592054778229815999513978778750988183860879331374669702961846211862598127885431833922004432214371165221453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35029947022854213315851647679013938299267645428444922208694955389856196422997561018884432554243086276070840319117425781224064398200993690339804985285892052877627545878527 rfl
  have hInt119 : (61589339158171334996829330230861963677690878710860873664370989607592054778229815999513978778750988183860879331374669702961846211862598127885431833922004432214371165221453 : Int) * 1099511627776 ≤ (1104681775414 : Int) * 61301087841425394067296231729617960070727566788016097146260011065160770043187115541200366913228186108608457360342632485900571043972427917429005877248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26271140818571180751444584050604021771459921359571174937565055675304573620189554522315934358985099832537617041225206704676506645771434227089200891962107947122372454121472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P04LogY) * q11EdgeS002G001082P04LogP6) / ((1 : Rat) - (q11EdgeS002G001082P04LogY ^ 2))))) + ((q11EdgeS002G001082P04LogUp - q11EdgeS002G001082P04LogDown) / q11EdgeS002G001082P04LogDown)) + ((q11EdgeS002G001082P04LogK : Rat) * L2.hi))) = N3.frac (1104681775414) 1099511627776 := root129_rup_cert (1104681775414 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G001082P04LogPositive.lo = N3.frac (69042610855) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G001082P04LogPositive.hi = N3.frac (552340887707) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1104681773680 : Int) * 68719476736 = (69042610855 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P04LogY) * q11EdgeS002G001082P04LogP6) / ((1 : Rat) - (q11EdgeS002G001082P04LogY ^ 2))))) + ((q11EdgeS002G001082P04LogK : Rat) * L2.lo))) = q11EdgeS002G001082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1104681775414 : Int) * 549755813888 = (552340887707 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G001082P04LogY * q11EdgeS002G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P04LogY) * q11EdgeS002G001082P04LogP6) / ((1 : Rat) - (q11EdgeS002G001082P04LogY ^ 2))))) + ((q11EdgeS002G001082P04LogUp - q11EdgeS002G001082P04LogDown) / q11EdgeS002G001082P04LogDown)) + ((q11EdgeS002G001082P04LogK : Rat) * L2.hi))) = q11EdgeS002G001082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G001082P04LogValue : QI := ⟨((69042610855 : Rat) / 68719476736), ((552340887707 : Rat) / 549755813888)⟩
theorem q11EdgeS002G001082P04LogValue_exact : logI q11EdgeS002G001082P04LogArgument = q11EdgeS002G001082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082P04LogArgument q11EdgeS002G001082P04LogK q11EdgeS002G001082P04LogPositive q11EdgeS002G001082P04LogValue q11EdgeS002G001082P04LogK_exact q11EdgeS002G001082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P04LogArgument = N3.frac (68813370875114643842241722811520992542357561) (25196267012908894844929516528876464025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25196267012908894844929516528876464025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25196267012908894844929516528876464024999999 rfl
  have hInt7 : (0 : Int) * 25196267012908894844929516528876464025000000 < (68813370875114643842241722811520992542357561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68813370875114643842241722811520992542357560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P04LogPositive.lo = N3.frac (69042610855) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G001082P04LogPositive.hi = N3.frac (552340887707) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G001082P04LogValue.lo = N3.frac (69042610855) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G001082P04LogValue.hi = N3.frac (552340887707) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (69042610855 : Int) * 68719476736 = (69042610855 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G001082P04LogPositive.lo = q11EdgeS002G001082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (552340887707 : Int) * 549755813888 = (552340887707 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G001082P04LogPositive.hi = q11EdgeS002G001082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082P04AtanMagnitude : Rat := ((8264366584416087804331 : Rat) / 716669961350000000000)
def q11EdgeS002G001082P04AtanReduced : Rat := ((716669961350000000000 : Rat) / 8264366584416087804331)
def q11EdgeS002G001082P04AtanRatio : Rat := ((716669961350000000000 : Rat) / 8264366584416087804331)
def q11EdgeS002G001082P04AtanDown : Rat := ((2979610369 : Rat) / 34359738368)
def q11EdgeS002G001082P04AtanUp : Rat := ((95347531809 : Rat) / 1099511627776)
def q11EdgeS002G001082P04AtanIndex : Nat := 0
theorem q11EdgeS002G001082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082P04AtanArgument = q11EdgeS002G001082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082P04AtanArgument = N3.frac (8264366584416087804331) (716669961350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (0 : Int) * 716669961350000000000 ≤ (8264366584416087804331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8264366584416087804331 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082P04AtanMagnitude = N3.frac (8264366584416087804331) (716669961350000000000) := rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8264366584416087804331 : Int) * 716669961350000000000 = (8264366584416087804331 : Int) * 716669961350000000000 := rfl
  have hBridge11 : q11EdgeS002G001082P04AtanArgument = q11EdgeS002G001082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082P04AtanMagnitude = q11EdgeS002G001082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G001082P04AtanMagnitude = N3.frac (8264366584416087804331) (716669961350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (1 : Int) * 716669961350000000000 < (8264366584416087804331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7547696623066087804330 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8264366584416087804331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8264366584416087804331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 716669961350000000000 * (8264366584416087804331 : Int) = (716669961350000000000 : Int) * 1 * (8264366584416087804331 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082P04AtanMagnitude) = N3.frac (716669961350000000000) (8264366584416087804331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082P04AtanReduced = N3.frac (716669961350000000000) (8264366584416087804331) := rfl
  have hInt14 : (8264366584416087804331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8264366584416087804331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (716669961350000000000 : Int) * 8264366584416087804331 = (716669961350000000000 : Int) * 8264366584416087804331 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082P04AtanMagnitude) = q11EdgeS002G001082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082P04AtanIndex_exact : atIdx q11EdgeS002G001082P04AtanReduced = q11EdgeS002G001082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G001082P04AtanReduced = N3.frac (716669961350000000000) (8264366584416087804331) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8264366584416087804331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8264366584416087804330 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (716669961350000000000 : Int) * 8 < (1 : Int) * 8264366584416087804331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2531006893616087804330 rfl
  have hBridge13 : q11EdgeS002G001082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G001082P04AtanIndex]
theorem q11EdgeS002G001082P04AtanRatio_exact : (q11EdgeS002G001082P04AtanReduced - (q11EdgeS002G001082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082P04AtanReduced * ((q11EdgeS002G001082P04AtanIndex : Rat) / 4)) = q11EdgeS002G001082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G001082P04AtanReduced = N3.frac (716669961350000000000) (8264366584416087804331) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G001082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G001082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G001082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8264366584416087804331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8264366584416087804331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((716669961350000000000 : Int) * 1 - (0 : Int) * 8264366584416087804331) * (8264366584416087804331 : Int) = (716669961350000000000 : Int) * 8264366584416087804331 * 1 := rfl
  have hBridge16 : (q11EdgeS002G001082P04AtanReduced - ((q11EdgeS002G001082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (716669961350000000000) (8264366584416087804331) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8264366584416087804331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (716669961350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8264366584416087804331 * 1 := rfl
  have hBridge22 : (q11EdgeS002G001082P04AtanReduced * ((q11EdgeS002G001082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082P04AtanReduced * ((q11EdgeS002G001082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8264366584416087804331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8264366584416087804331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (716669961350000000000 : Int) * 1 * (8264366584416087804331 : Int) = (716669961350000000000 : Int) * 8264366584416087804331 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P04AtanReduced - ((q11EdgeS002G001082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P04AtanReduced * ((q11EdgeS002G001082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (716669961350000000000) (8264366584416087804331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082P04AtanRatio = N3.frac (716669961350000000000) (8264366584416087804331) := rfl
  have hInt35 : (8264366584416087804331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8264366584416087804331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (716669961350000000000 : Int) * 8264366584416087804331 = (716669961350000000000 : Int) * 8264366584416087804331 := rfl
  have hBridge38 : ((q11EdgeS002G001082P04AtanReduced - ((q11EdgeS002G001082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P04AtanReduced * ((q11EdgeS002G001082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082P04AtanDown_exact : rdn q11EdgeS002G001082P04AtanRatio = q11EdgeS002G001082P04AtanDown := by
  have hBridge1 : q11EdgeS002G001082P04AtanRatio = N3.frac (716669961350000000000) (8264366584416087804331) := rfl
  have hInt2 : 0 < (8264366584416087804331 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (95347531808 : Int) * 8264366584416087804331 ≤ (716669961350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1516257427229097339552 rfl
  have hInt4 : (716669961350000000000 : Int) * 1099511627776 < ((95347531808 : Int)+1) * 8264366584416087804331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6748109157186990464778 rfl
  have hBridge5 : (rdn q11EdgeS002G001082P04AtanRatio) = N3.frac (95347531808) 1099511627776 := root129_rdn_cert (95347531808 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P04AtanDown = N3.frac (2979610369) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95347531808 : Int) * 34359738368 = (2979610369 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082P04AtanRatio) = q11EdgeS002G001082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082P04AtanUp_exact : rup q11EdgeS002G001082P04AtanRatio = q11EdgeS002G001082P04AtanUp := by
  have hBridge1 : q11EdgeS002G001082P04AtanRatio = N3.frac (716669961350000000000) (8264366584416087804331) := rfl
  have hInt2 : 0 < (8264366584416087804331 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((95347531809 : Int)-1) * 8264366584416087804331 < (716669961350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1516257427229097339551 rfl
  have hInt4 : (716669961350000000000 : Int) * 1099511627776 ≤ (95347531809 : Int) * 8264366584416087804331 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6748109157186990464779 rfl
  have hBridge5 : (rup q11EdgeS002G001082P04AtanRatio) = N3.frac (95347531809) 1099511627776 := root129_rup_cert (95347531809 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P04AtanUp = N3.frac (95347531809) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95347531809 : Int) * 1099511627776 = (95347531809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082P04AtanRatio) = q11EdgeS002G001082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082P04AtanH0 : Rat := ((7927141629335690170653887476305924162223777616009543981794826385657816389290287126597839536110044653305973957 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS002G001082P04AtanH1 : Rat := ((2233712654838432135177437694840033855241079238653540964010374090212593856480652878686523 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS002G001082P04AtanH2 : Rat := ((1134245017649496687730085985910513664954632283019894430216743280837 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS002G001082P04AtanH3 : Rat := ((137183759991143038904733482729101766492947519 : Rat) / (693 * 2 ^ 140))
def q11EdgeS002G001082P04AtanH4 : Rat := ((12906605126332053492215 : Rat) / (99 * 2 ^ 70))
def q11EdgeS002G001082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P04AtanP1 : Rat := ((8878077951052316161 : Rat) / (1 * 2 ^ 70))
def q11EdgeS002G001082P04AtanP2 : Rat := ((78820268104961292311912869202701777921 : Rat) / (1 * 2 ^ 140))
def q11EdgeS002G001082P04AtanP3 : Rat := ((699772484358688976819101778569011700072109207719701281281 : Rat) / (1 * 2 ^ 210))
def q11EdgeS002G001082P04AtanP4 : Rat := ((6212634664137978390319496770198620502794220632832215110567941470334403082241 : Rat) / (1 * 2 ^ 280))
def q11EdgeS002G001082P04AtanP5 : Rat := ((55156254829626697564133219524598562210942595122779039052119040306945489828590853123680416396801 : Rat) / (1 * 2 ^ 350))
def q11EdgeS002G001082P04AtanP6 : Rat := ((489681529865531608712900322567644698629368506527260913221787114550848972509970872181723002258083642611513081000961 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS002G001082P04AtanH6_exact : hsum (-q11EdgeS002G001082P04AtanDown ^ 2) 6 0 = q11EdgeS002G001082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G001082P04AtanDown = N3.frac (2979610369) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2979610369 : Int) * (2979610369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (8878077951052316161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P04AtanDown ^ 2) = (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) := pow_two q11EdgeS002G001082P04AtanDown
  have hBridge8 : (q11EdgeS002G001082P04AtanDown ^ 2) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P04AtanDown ^ 2)) = N3.frac (-8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082P04AtanH5_exact : hsum (-q11EdgeS002G001082P04AtanDown ^ 2) 5 1 = q11EdgeS002G001082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G001082P04AtanDown = N3.frac (2979610369) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2979610369 : Int) * (2979610369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (8878077951052316161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P04AtanDown ^ 2) = (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) := pow_two q11EdgeS002G001082P04AtanDown
  have hBridge8 : (q11EdgeS002G001082P04AtanDown ^ 2) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P04AtanDown ^ 2)) = N3.frac (-8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8878077951052316161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH6)) = q11EdgeS002G001082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P04AtanDown ^ 2) 5 0 q11EdgeS002G001082P04AtanH6 q11EdgeS002G001082P04AtanH5 q11EdgeS002G001082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_36003ffcffdecb21 : q11EdgeS002G001082P04AtanH4 = N3.frac (12906605126332053492215) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P04AtanH4_exact : hsum (-q11EdgeS002G001082P04AtanDown ^ 2) 4 2 = q11EdgeS002G001082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G001082P04AtanDown = N3.frac (2979610369) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2979610369 : Int) * (2979610369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (8878077951052316161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P04AtanDown ^ 2) = (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) := pow_two q11EdgeS002G001082P04AtanDown
  have hBridge8 : (q11EdgeS002G001082P04AtanDown ^ 2) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P04AtanDown ^ 2)) = N3.frac (-8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P04AtanH4 = N3.frac (12906605126332053492215) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_36003ffcffdecb21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8878077951052316161 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-8878077951052316161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH5) = N3.frac (-8878077951052316161) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-8878077951052316161 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12906605126332053492215 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH5)) = N3.frac (12906605126332053492215) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12906605126332053492215 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12906605126332053492215 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH5)) = q11EdgeS002G001082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P04AtanDown ^ 2) 4 1 q11EdgeS002G001082P04AtanH5 q11EdgeS002G001082P04AtanH4 q11EdgeS002G001082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9fb7a217c73016f2 : q11EdgeS002G001082P04AtanH3 = N3.frac (137183759991143038904733482729101766492947519) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P04AtanH3_exact : hsum (-q11EdgeS002G001082P04AtanDown ^ 2) 3 3 = q11EdgeS002G001082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G001082P04AtanDown = N3.frac (2979610369) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2979610369 : Int) * (2979610369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (8878077951052316161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P04AtanDown ^ 2) = (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) := pow_two q11EdgeS002G001082P04AtanDown
  have hBridge8 : (q11EdgeS002G001082P04AtanDown ^ 2) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P04AtanDown ^ 2)) = N3.frac (-8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P04AtanH3 = N3.frac (137183759991143038904733482729101766492947519) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_9fb7a217c73016f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P04AtanH4 = N3.frac (12906605126332053492215) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_36003ffcffdecb21
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8878077951052316161 : Int) * (12906605126332053492215 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-114585846395027397645539154701424332186615 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH4) = N3.frac (-114585846395027397645539154701424332186615) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-114585846395027397645539154701424332186615 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137183759991143038904733482729101766492947519 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH4)) = N3.frac (137183759991143038904733482729101766492947519) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137183759991143038904733482729101766492947519 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137183759991143038904733482729101766492947519 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH4)) = q11EdgeS002G001082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P04AtanDown ^ 2) 3 2 q11EdgeS002G001082P04AtanH4 q11EdgeS002G001082P04AtanH3 q11EdgeS002G001082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8f2d053360b640b0 : q11EdgeS002G001082P04AtanH2 = N3.frac (1134245017649496687730085985910513664954632283019894430216743280837) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P04AtanH2_exact : hsum (-q11EdgeS002G001082P04AtanDown ^ 2) 2 4 = q11EdgeS002G001082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G001082P04AtanDown = N3.frac (2979610369) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2979610369 : Int) * (2979610369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (8878077951052316161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P04AtanDown ^ 2) = (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) := pow_two q11EdgeS002G001082P04AtanDown
  have hBridge8 : (q11EdgeS002G001082P04AtanDown ^ 2) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P04AtanDown ^ 2)) = N3.frac (-8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P04AtanH2 = N3.frac (1134245017649496687730085985910513664954632283019894430216743280837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_8f2d053360b640b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P04AtanH3 = N3.frac (137183759991143038904733482729101766492947519) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_9fb7a217c73016f2
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8878077951052316161 : Int) * (137183759991143038904733482729101766492947519 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-1217928114819819896661531520346046999680734372835283016768554559 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH3) = N3.frac (-1217928114819819896661531520346046999680734372835283016768554559) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-1217928114819819896661531520346046999680734372835283016768554559 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1134245017649496687730085985910513664954632283019894430216743280837 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH3)) = N3.frac (1134245017649496687730085985910513664954632283019894430216743280837) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1134245017649496687730085985910513664954632283019894430216743280837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1134245017649496687730085985910513664954632283019894430216743280837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH3)) = q11EdgeS002G001082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P04AtanDown ^ 2) 2 3 q11EdgeS002G001082P04AtanH3 q11EdgeS002G001082P04AtanH2 q11EdgeS002G001082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_da4193af7935cf74 : q11EdgeS002G001082P04AtanH1 = N3.frac (2233712654838432135177437694840033855241079238653540964010374090212593856480652878686523) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P04AtanH1_exact : hsum (-q11EdgeS002G001082P04AtanDown ^ 2) 1 5 = q11EdgeS002G001082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G001082P04AtanDown = N3.frac (2979610369) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2979610369 : Int) * (2979610369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (8878077951052316161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P04AtanDown ^ 2) = (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) := pow_two q11EdgeS002G001082P04AtanDown
  have hBridge8 : (q11EdgeS002G001082P04AtanDown ^ 2) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P04AtanDown ^ 2)) = N3.frac (-8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P04AtanH1 = N3.frac (2233712654838432135177437694840033855241079238653540964010374090212593856480652878686523) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_da4193af7935cf74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P04AtanH2 = N3.frac (1134245017649496687730085985910513664954632283019894430216743280837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_8f2d053360b640b0
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8878077951052316161 : Int) * (1134245017649496687730085985910513664954632283019894430216743280837 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-10069915682284941734540807541130481930900660451680183035469243035840592931362936706757 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH2) = N3.frac (-10069915682284941734540807541130481930900660451680183035469243035840592931362936706757) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-10069915682284941734540807541130481930900660451680183035469243035840592931362936706757 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2233712654838432135177437694840033855241079238653540964010374090212593856480652878686523 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH2)) = N3.frac (2233712654838432135177437694840033855241079238653540964010374090212593856480652878686523) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2233712654838432135177437694840033855241079238653540964010374090212593856480652878686523 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2233712654838432135177437694840033855241079238653540964010374090212593856480652878686523 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH2)) = q11EdgeS002G001082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P04AtanDown ^ 2) 1 4 q11EdgeS002G001082P04AtanH2 q11EdgeS002G001082P04AtanH1 q11EdgeS002G001082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d58863db715887e2 : q11EdgeS002G001082P04AtanH0 = N3.frac (7927141629335690170653887476305924162223777616009543981794826385657816389290287126597839536110044653305973957) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P04AtanH0_exact : hsum (-q11EdgeS002G001082P04AtanDown ^ 2) 0 6 = q11EdgeS002G001082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G001082P04AtanDown = N3.frac (2979610369) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2979610369 : Int) * (2979610369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (8878077951052316161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P04AtanDown ^ 2) = (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) := pow_two q11EdgeS002G001082P04AtanDown
  have hBridge8 : (q11EdgeS002G001082P04AtanDown ^ 2) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P04AtanDown ^ 2)) = N3.frac (-8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P04AtanH0 = N3.frac (7927141629335690170653887476305924162223777616009543981794826385657816389290287126597839536110044653305973957) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_d58863db715887e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P04AtanH1 = N3.frac (2233712654838432135177437694840033855241079238653540964010374090212593856480652878686523) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_da4193af7935cf74
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8878077951052316161 : Int) * (2233712654838432135177437694840033855241079238653540964010374090212593856480652878686523 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-19831075069907617077606925915807087636320071458550111955918942817871376356312733364774750416540850605798203 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH1) = N3.frac (-19831075069907617077606925915807087636320071458550111955918942817871376356312733364774750416540850605798203) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-19831075069907617077606925915807087636320071458550111955918942817871376356312733364774750416540850605798203 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7927141629335690170653887476305924162223777616009543981794826385657816389290287126597839536110044653305973957 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH1)) = N3.frac (7927141629335690170653887476305924162223777616009543981794826385657816389290287126597839536110044653305973957) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7927141629335690170653887476305924162223777616009543981794826385657816389290287126597839536110044653305973957 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7927141629335690170653887476305924162223777616009543981794826385657816389290287126597839536110044653305973957 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P04AtanDown ^ 2)) * q11EdgeS002G001082P04AtanH1)) = q11EdgeS002G001082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P04AtanDown ^ 2) 0 5 q11EdgeS002G001082P04AtanH1 q11EdgeS002G001082P04AtanH0 q11EdgeS002G001082P04AtanH1_exact hBridge33
theorem q11EdgeS002G001082P04AtanP0_exact : (q11EdgeS002G001082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G001082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_061e56bf0bd04d2c : q11EdgeS002G001082P04AtanP1 = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P04AtanP1_exact : (q11EdgeS002G001082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G001082P04AtanP1 = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_061e56bf0bd04d2c
  have hBridge2 : q11EdgeS002G001082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P04AtanDown = N3.frac (2979610369) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2979610369 : Int) * (2979610369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (8878077951052316161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P04AtanDown ^ 2) = (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) := pow_two q11EdgeS002G001082P04AtanDown
  have hBridge10 : (q11EdgeS002G001082P04AtanDown ^ 2) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8878077951052316161 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (8878077951052316161 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P04AtanP0 * (q11EdgeS002G001082P04AtanDown ^ 2)) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8878077951052316161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (8878077951052316161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P04AtanP0 * (q11EdgeS002G001082P04AtanDown ^ 2)) = q11EdgeS002G001082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P04AtanDown ^ 2) 0 q11EdgeS002G001082P04AtanP0 q11EdgeS002G001082P04AtanP1 q11EdgeS002G001082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_71cac3ca11a774e8 : q11EdgeS002G001082P04AtanP2 = N3.frac (78820268104961292311912869202701777921) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P04AtanP2_exact : (q11EdgeS002G001082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G001082P04AtanP2 = N3.frac (78820268104961292311912869202701777921) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_71cac3ca11a774e8
  have hBridge2 : q11EdgeS002G001082P04AtanP1 = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_061e56bf0bd04d2c
  have hBridge3 : q11EdgeS002G001082P04AtanDown = N3.frac (2979610369) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2979610369 : Int) * (2979610369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (8878077951052316161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P04AtanDown ^ 2) = (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) := pow_two q11EdgeS002G001082P04AtanDown
  have hBridge10 : (q11EdgeS002G001082P04AtanDown ^ 2) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8878077951052316161 : Int) * (8878077951052316161 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (78820268104961292311912869202701777921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P04AtanP1 * (q11EdgeS002G001082P04AtanDown ^ 2)) = N3.frac (78820268104961292311912869202701777921) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78820268104961292311912869202701777921 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (78820268104961292311912869202701777921 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P04AtanP1 * (q11EdgeS002G001082P04AtanDown ^ 2)) = q11EdgeS002G001082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P04AtanDown ^ 2) 1 q11EdgeS002G001082P04AtanP1 q11EdgeS002G001082P04AtanP2 q11EdgeS002G001082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_354bc5472256c0c5 : q11EdgeS002G001082P04AtanP3 = N3.frac (699772484358688976819101778569011700072109207719701281281) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P04AtanP3_exact : (q11EdgeS002G001082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G001082P04AtanP3 = N3.frac (699772484358688976819101778569011700072109207719701281281) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_354bc5472256c0c5
  have hBridge2 : q11EdgeS002G001082P04AtanP2 = N3.frac (78820268104961292311912869202701777921) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_71cac3ca11a774e8
  have hBridge3 : q11EdgeS002G001082P04AtanDown = N3.frac (2979610369) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2979610369 : Int) * (2979610369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (8878077951052316161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P04AtanDown ^ 2) = (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) := pow_two q11EdgeS002G001082P04AtanDown
  have hBridge10 : (q11EdgeS002G001082P04AtanDown ^ 2) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78820268104961292311912869202701777921 : Int) * (8878077951052316161 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (699772484358688976819101778569011700072109207719701281281 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P04AtanP2 * (q11EdgeS002G001082P04AtanDown ^ 2)) = N3.frac (699772484358688976819101778569011700072109207719701281281) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (699772484358688976819101778569011700072109207719701281281 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (699772484358688976819101778569011700072109207719701281281 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P04AtanP2 * (q11EdgeS002G001082P04AtanDown ^ 2)) = q11EdgeS002G001082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P04AtanDown ^ 2) 2 q11EdgeS002G001082P04AtanP2 q11EdgeS002G001082P04AtanP3 q11EdgeS002G001082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a470f4debefc7454 : q11EdgeS002G001082P04AtanP4 = N3.frac (6212634664137978390319496770198620502794220632832215110567941470334403082241) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P04AtanP4_exact : (q11EdgeS002G001082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G001082P04AtanP4 = N3.frac (6212634664137978390319496770198620502794220632832215110567941470334403082241) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a470f4debefc7454
  have hBridge2 : q11EdgeS002G001082P04AtanP3 = N3.frac (699772484358688976819101778569011700072109207719701281281) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_354bc5472256c0c5
  have hBridge3 : q11EdgeS002G001082P04AtanDown = N3.frac (2979610369) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2979610369 : Int) * (2979610369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (8878077951052316161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P04AtanDown ^ 2) = (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) := pow_two q11EdgeS002G001082P04AtanDown
  have hBridge10 : (q11EdgeS002G001082P04AtanDown ^ 2) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (699772484358688976819101778569011700072109207719701281281 : Int) * (8878077951052316161 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (6212634664137978390319496770198620502794220632832215110567941470334403082241 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P04AtanP3 * (q11EdgeS002G001082P04AtanDown ^ 2)) = N3.frac (6212634664137978390319496770198620502794220632832215110567941470334403082241) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6212634664137978390319496770198620502794220632832215110567941470334403082241 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (6212634664137978390319496770198620502794220632832215110567941470334403082241 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P04AtanP3 * (q11EdgeS002G001082P04AtanDown ^ 2)) = q11EdgeS002G001082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P04AtanDown ^ 2) 3 q11EdgeS002G001082P04AtanP3 q11EdgeS002G001082P04AtanP4 q11EdgeS002G001082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c908112631e53e27 : q11EdgeS002G001082P04AtanP5 = N3.frac (55156254829626697564133219524598562210942595122779039052119040306945489828590853123680416396801) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P04AtanP5_exact : (q11EdgeS002G001082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G001082P04AtanP5 = N3.frac (55156254829626697564133219524598562210942595122779039052119040306945489828590853123680416396801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_c908112631e53e27
  have hBridge2 : q11EdgeS002G001082P04AtanP4 = N3.frac (6212634664137978390319496770198620502794220632832215110567941470334403082241) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a470f4debefc7454
  have hBridge3 : q11EdgeS002G001082P04AtanDown = N3.frac (2979610369) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2979610369 : Int) * (2979610369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (8878077951052316161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P04AtanDown ^ 2) = (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) := pow_two q11EdgeS002G001082P04AtanDown
  have hBridge10 : (q11EdgeS002G001082P04AtanDown ^ 2) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6212634664137978390319496770198620502794220632832215110567941470334403082241 : Int) * (8878077951052316161 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (55156254829626697564133219524598562210942595122779039052119040306945489828590853123680416396801 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P04AtanP4 * (q11EdgeS002G001082P04AtanDown ^ 2)) = N3.frac (55156254829626697564133219524598562210942595122779039052119040306945489828590853123680416396801) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55156254829626697564133219524598562210942595122779039052119040306945489828590853123680416396801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (55156254829626697564133219524598562210942595122779039052119040306945489828590853123680416396801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P04AtanP4 * (q11EdgeS002G001082P04AtanDown ^ 2)) = q11EdgeS002G001082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P04AtanDown ^ 2) 4 q11EdgeS002G001082P04AtanP4 q11EdgeS002G001082P04AtanP5 q11EdgeS002G001082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3330c184f4e4935c : q11EdgeS002G001082P04AtanP6 = N3.frac (489681529865531608712900322567644698629368506527260913221787114550848972509970872181723002258083642611513081000961) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P04AtanP6_exact : (q11EdgeS002G001082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G001082P04AtanP6 = N3.frac (489681529865531608712900322567644698629368506527260913221787114550848972509970872181723002258083642611513081000961) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_3330c184f4e4935c
  have hBridge2 : q11EdgeS002G001082P04AtanP5 = N3.frac (55156254829626697564133219524598562210942595122779039052119040306945489828590853123680416396801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_c908112631e53e27
  have hBridge3 : q11EdgeS002G001082P04AtanDown = N3.frac (2979610369) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2979610369 : Int) * (2979610369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (8878077951052316161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P04AtanDown ^ 2) = (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanDown) := pow_two q11EdgeS002G001082P04AtanDown
  have hBridge10 : (q11EdgeS002G001082P04AtanDown ^ 2) = N3.frac (8878077951052316161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55156254829626697564133219524598562210942595122779039052119040306945489828590853123680416396801 : Int) * (8878077951052316161 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (489681529865531608712900322567644698629368506527260913221787114550848972509970872181723002258083642611513081000961 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P04AtanP5 * (q11EdgeS002G001082P04AtanDown ^ 2)) = N3.frac (489681529865531608712900322567644698629368506527260913221787114550848972509970872181723002258083642611513081000961) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (489681529865531608712900322567644698629368506527260913221787114550848972509970872181723002258083642611513081000961 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (489681529865531608712900322567644698629368506527260913221787114550848972509970872181723002258083642611513081000961 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P04AtanP5 * (q11EdgeS002G001082P04AtanDown ^ 2)) = q11EdgeS002G001082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P04AtanDown ^ 2) 5 q11EdgeS002G001082P04AtanP5 q11EdgeS002G001082P04AtanP6 q11EdgeS002G001082P04AtanP5_exact hBridge19
def q11EdgeS002G001082P04AtanSeries : QI := ⟨((362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911 : Rat) / (45045 * 2 ^ 455)), ((362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS002G001082P04AtanShifted : QI := ⟨((362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911 : Rat) / (45045 * 2 ^ 455)), ((362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS002G001082P04AtanPositive : QI := ⟨((118643738477210122817416216466294358982595497333504129973918304516606256889862590137345605178424238213181724217623077107252300796276106269919515389748661851 : Rat) / (859165191650390625 * 2 ^ 455)), ((118643738477283014078908025265398750525372168077741247345553701223960168586743715412969400826832620411478347454448609350007522571165106327241832176007950757 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS002G001082P04AtanValue : QI := ⟨((101999951687 : Rat) / 68719476736), ((815999613497 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c9480c7f657aafa0 : q11EdgeS002G001082P04AtanSeries.lo = N3.frac (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2062c48d5f817c84 : q11EdgeS002G001082P04AtanSeries.hi = N3.frac (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P04AtanSeries_exact : atser q11EdgeS002G001082P04AtanRatio = q11EdgeS002G001082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082P04AtanRatio q11EdgeS002G001082P04AtanDown q11EdgeS002G001082P04AtanUp q11EdgeS002G001082P04AtanH0 q11EdgeS002G001082P04AtanP6 q11EdgeS002G001082P04AtanSeries
    q11EdgeS002G001082P04AtanDown_exact q11EdgeS002G001082P04AtanUp_exact q11EdgeS002G001082P04AtanH0_exact q11EdgeS002G001082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P04AtanDown = N3.frac (2979610369) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G001082P04AtanUp = N3.frac (95347531809) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082P04AtanH0 = N3.frac (7927141629335690170653887476305924162223777616009543981794826385657816389290287126597839536110044653305973957) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_d58863db715887e2
  have hBridge7 : q11EdgeS002G001082P04AtanP6 = N3.frac (489681529865531608712900322567644698629368506527260913221787114550848972509970872181723002258083642611513081000961) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_3330c184f4e4935c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (2979610369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2979610369 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2979610369 : Int) * (7927141629335690170653887476305924162223777616009543981794826385657816389290287126597839536110044653305973957 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (23619793395300177014251702634560373449889605883012137651117411929260822599427480073398138374791638974043490131921160133 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanH0) = N3.frac (23619793395300177014251702634560373449889605883012137651117411929260822599427480073398138374791638974043490131921160133) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2979610369 : Int) * (489681529865531608712900322567644698629368506527260913221787114550848972509970872181723002258083642611513081000961 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (1459060163895121157018208545185998847943946489970670798204046083226300376243705166640635509813996435594554614929600294564609 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanP6) = N3.frac (1459060163895121157018208545185998847943946489970670798204046083226300376243705166640635509813996435594554614929600294564609) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1459060163895121157018208545185998847943946489970670798204046083226300376243705166640635509813996435594554614929600294564609 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (1459060163895121157018208545185998847943946489970670798204046083226300376243705166640635509813996435594554614929600294564609 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanP6) / (13 : Rat)) = N3.frac (1459060163895121157018208545185998847943946489970670798204046083226300376243705166640635509813996435594554614929600294564609) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((23619793395300177014251702634560373449889605883012137651117411929260822599427480073398138374791638974043490131921160133 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (1459060163895121157018208545185998847943946489970670798204046083226300376243705166640635509813996435594554614929600294564609 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanH0) - ((q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanP6) / (13 : Rat))) = N3.frac (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((23619793395300177014251702634560373449889605883012137651117411929260822599427480073398138374791638974043490131921160133 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (1459060163895121157018208545185998847943946489970670798204046083226300376243705166640635509813996435594554614929600294564609 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (362509292152387016383778769786948860663666891140408490844870000160877883846180408108502592696899469971323326676749063799460577647903483910281 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanH0) + ((q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanP6) / (13 : Rat))) = N3.frac (362509292152387016383778769786948860663666891140408490844870000160877883846180408108502592696899469971323326676749063799460577647903483910281) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((95347531809 : Int) * 34359738368 - (2979610369 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS002G001082P04AtanUp - q11EdgeS002G001082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((362509292152387016383778769786948860663666891140408490844870000160877883846180408108502592696899469971323326676749063799460577647903483910281 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanH0) + ((q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P04AtanUp - q11EdgeS002G001082P04AtanDown)) = N3.frac (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082P04AtanSeries.lo = N3.frac (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c9480c7f657aafa0
  have hBridge52 : q11EdgeS002G001082P04AtanSeries.hi = N3.frac (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2062c48d5f817c84
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanH0) - ((q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanP6) / (13 : Rat))) = q11EdgeS002G001082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanH0) + ((q11EdgeS002G001082P04AtanDown * q11EdgeS002G001082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P04AtanUp - q11EdgeS002G001082P04AtanDown)) = q11EdgeS002G001082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_600f2ea1510c68ff : q11EdgeS002G001082P04AtanShifted.lo = N3.frac (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_620ef072fa921d29 : q11EdgeS002G001082P04AtanShifted.hi = N3.frac (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P04AtanShifted_exact : atanS q11EdgeS002G001082P04AtanReduced = q11EdgeS002G001082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082P04AtanReduced q11EdgeS002G001082P04AtanRatio q11EdgeS002G001082P04AtanIndex q11EdgeS002G001082P04AtanSeries q11EdgeS002G001082P04AtanShifted
    q11EdgeS002G001082P04AtanIndex_exact q11EdgeS002G001082P04AtanRatio_exact q11EdgeS002G001082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P04AtanSeries.lo = N3.frac (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c9480c7f657aafa0
  have hBridge5 : q11EdgeS002G001082P04AtanSeries.hi = N3.frac (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2062c48d5f817c84
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G001082P04AtanSeries.lo) = N3.frac (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G001082P04AtanSeries.hi) = N3.frac (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G001082P04AtanShifted.lo = N3.frac (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_600f2ea1510c68ff
  have hBridge17 : q11EdgeS002G001082P04AtanShifted.hi = N3.frac (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_620ef072fa921d29
  have hInt18 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G001082P04AtanSeries.lo) = q11EdgeS002G001082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G001082P04AtanSeries.hi) = q11EdgeS002G001082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G001082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_69845e3666c0ea62 : q11EdgeS002G001082P04AtanPositive.lo = N3.frac (118643738477210122817416216466294358982595497333504129973918304516606256889862590137345605178424238213181724217623077107252300796276106269919515389748661851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_068029905626fb9f : q11EdgeS002G001082P04AtanPositive.hi = N3.frac (118643738477283014078908025265398750525372168077741247345553701223960168586743715412969400826832620411478347454448609350007522571165106327241832176007950757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G001082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P04AtanPositive_exact : atanP q11EdgeS002G001082P04AtanMagnitude = q11EdgeS002G001082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082P04AtanMagnitude q11EdgeS002G001082P04AtanReduced q11EdgeS002G001082P04AtanShifted q11EdgeS002G001082P04AtanPositive
    q11EdgeS002G001082P04AtanReduced_exact q11EdgeS002G001082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P04AtanMagnitude = N3.frac (8264366584416087804331) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (1 : Int) * 716669961350000000000 < (8264366584416087804331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7547696623066087804330 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082P04AtanShifted.lo = N3.frac (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_600f2ea1510c68ff
  have hBridge24 : q11EdgeS002G001082P04AtanShifted.hi = N3.frac (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_620ef072fa921d29
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (362509292156198506446390833548841855870109921091009513429718134243780540484021766043381267202204512913308219477511911306105976326279830984841 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (118643738477210122817416216466294358982595497333504129973918304516606256889862590137345605178424238213181724217623077107252300796276106269919515389748661851 : Int) * 100000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P04AtanShifted.hi) = N3.frac (118643738477210122817416216466294358982595497333504129973918304516606256889862590137345605178424238213181724217623077107252300796276106269919515389748661851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (362509292152376905096842976597330724478448752168392239295694503412246329806823649846895223820094650367240315681450393535979115517862151169911 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (118643738477283014078908025265398750525372168077741247345553701223960168586743715412969400826832620411478347454448609350007522571165106327241832176007950757 : Int) * 200000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P04AtanShifted.lo) = N3.frac (118643738477283014078908025265398750525372168077741247345553701223960168586743715412969400826832620411478347454448609350007522571165106327241832176007950757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082P04AtanPositive.lo = N3.frac (118643738477210122817416216466294358982595497333504129973918304516606256889862590137345605178424238213181724217623077107252300796276106269919515389748661851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_69845e3666c0ea62
  have hBridge46 : q11EdgeS002G001082P04AtanPositive.hi = N3.frac (118643738477283014078908025265398750525372168077741247345553701223960168586743715412969400826832620411478347454448609350007522571165106327241832176007950757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_068029905626fb9f
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (118643738477210122817416216466294358982595497333504129973918304516606256889862590137345605178424238213181724217623077107252300796276106269919515389748661851 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (118643738477210122817416216466294358982595497333504129973918304516606256889862590137345605178424238213181724217623077107252300796276106269919515389748661851 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P04AtanShifted.hi) = q11EdgeS002G001082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (118643738477283014078908025265398750525372168077741247345553701223960168586743715412969400826832620411478347454448609350007522571165106327241832176007950757 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (118643738477283014078908025265398750525372168077741247345553701223960168586743715412969400826832620411478347454448609350007522571165106327241832176007950757 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P04AtanShifted.lo) = q11EdgeS002G001082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082P04AtanValue_exact : atanI q11EdgeS002G001082P04AtanArgument = q11EdgeS002G001082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082P04AtanArgument q11EdgeS002G001082P04AtanMagnitude q11EdgeS002G001082P04AtanPositive q11EdgeS002G001082P04AtanValue
    q11EdgeS002G001082P04AtanMagnitude_exact q11EdgeS002G001082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P04AtanArgument = N3.frac (8264366584416087804331) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (0 : Int) * 716669961350000000000 ≤ (8264366584416087804331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8264366584416087804331 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P04AtanPositive.lo = N3.frac (118643738477210122817416216466294358982595497333504129973918304516606256889862590137345605178424238213181724217623077107252300796276106269919515389748661851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_69845e3666c0ea62
  have hBridge10 : q11EdgeS002G001082P04AtanPositive.hi = N3.frac (118643738477283014078908025265398750525372168077741247345553701223960168586743715412969400826832620411478347454448609350007522571165106327241832176007950757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_068029905626fb9f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1631999226992 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (118643738477210122817416216466294358982595497333504129973918304516606256889862590137345605178424238213181724217623077107252300796276106269919515389748661851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 70807136744350287574437219994802718180539620463498280041495154710712110640417845802081136291274742098329524017091348249814119341595840291634255310803173376 rfl
  have hInt13 : (118643738477210122817416216466294358982595497333504129973918304516606256889862590137345605178424238213181724217623077107252300796276106269919515389748661851 : Int) * 1099511627776 < ((1631999226992 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9125603333519859849376966837021413289088736695096060840779567022910684118048974159413677867420276970724547725472763041729010859480690908365744689196826623 rfl
  have hBridge14 : (rdn q11EdgeS002G001082P04AtanPositive.lo) = N3.frac (1631999226992) 1099511627776 := root129_rdn_cert (1631999226992 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1631999226994 : Int)-1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) < (118643738477283014078908025265398750525372168077741247345553701223960168586743715412969400826832620411478347454448609350007522571165106327241832176007950757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 71019186239984898944452349311403771545061555909705704041430592535821670053647233021672016584441152635502355423893113790355283883937146643114070347121426431 rfl
  have hInt17 : (118643738477283014078908025265398750525372168077741247345553701223960168586743715412969400826832620411478347454448609350007522571165106327241832176007950757 : Int) * 1099511627776 ≤ (1631999226994 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8913553837885248479361837520420359924566801248888636840844129197801124704819586939822797574253866433551716318670997501187846317139384556885929652878573568 rfl
  have hBridge18 : (rup q11EdgeS002G001082P04AtanPositive.hi) = N3.frac (1631999226994) 1099511627776 := root129_rup_cert (1631999226994 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082P04AtanValue.lo = N3.frac (101999951687) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G001082P04AtanValue.hi = N3.frac (815999613497) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1631999226992 : Int) * 68719476736 = (101999951687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082P04AtanPositive.lo) = q11EdgeS002G001082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1631999226994 : Int) * 549755813888 = (815999613497 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082P04AtanPositive.hi) = q11EdgeS002G001082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082P04 : EV := ⟨⟨((-667866474969 : Rat) / 1099511627776), ((-166966618385 : Rat) / 274877906944)⟩, ⟨((69042610855 : Rat) / 137438953472), ((552340887707 : Rat) / 1099511627776)⟩, ⟨((101999951687 : Rat) / 68719476736), ((815999613497 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G001082P04AtU_exact : edge q11EdgeS002G001082P04U q11EdgeS002G001082Y = q11EdgeS002G001082P04 := by
  refine q11Edge082_exact q11EdgeS002G001082P04U q11EdgeS002G001082Y q11EdgeS002G001082P04LogArgument q11EdgeS002G001082P04AtanArgument q11EdgeS002G001082P04LogValue q11EdgeS002G001082P04AtanValue q11EdgeS002G001082P04
    q11EdgeS002G001082P04LogArgument_exact q11EdgeS002G001082P04AtanArgument_exact q11EdgeS002G001082P04LogValue_exact q11EdgeS002G001082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P04U = N3.frac (8264366584416087804331) (5019588331019675845000) := rfl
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
  have hInt18 : (0 : Int) * 5019588331019675845000 ≤ (8264366584416087804331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8264366584416087804331 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082P04LogValue.lo = N3.frac (69042610855) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G001082P04LogValue.hi = N3.frac (552340887707) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (69042610855 : Int) * (137438953472 : Int) = (69042610855 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P04LogValue.lo) = N3.frac (69042610855) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (552340887707 : Int) * (1099511627776 : Int) = (552340887707 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P04LogValue.hi) = N3.frac (552340887707) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082P04AtanValue.lo = N3.frac (101999951687) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G001082P04AtanValue.hi = N3.frac (815999613497) (549755813888) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((69042610855 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-68396342617 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P04LogValue.lo) - (1 : Rat)) = N3.frac (-68396342617) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (689886967075607362777477283840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8264366584416087804331 : Int) * (-68396342617 : Int) * (689886967075607362777477283840000 : Int) = (-565252448420208794351778332474227 : Int) * 5019588331019675845000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P04LogValue.lo) - (1 : Rat))) = N3.frac (-565252448420208794351778332474227) (689886967075607362777477283840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538974193027818252169904128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (101999951687 : Int) * (538974193027818252169904128 : Int) = (114219220989412745777265625 : Int) * 1003917666203935169 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082P04AtanValue.lo) = N3.frac (114219220989412745777265625) (538974193027818252169904128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (689886967075607362777477283840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538974193027818252169904128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (689886967075607362777477283840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-565252448420208794351778332474227 : Int) * 538974193027818252169904128 + (114219220989412745777265625 : Int) * 689886967075607362777477283840000) * (689886967075607362777477283840000 : Int) = (-419051845553760479756878332474227 : Int) * 689886967075607362777477283840000 * 538974193027818252169904128 := rfl
  have hBridge57 : ((q11EdgeS002G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P04AtanValue.lo)) = N3.frac (-419051845553760479756878332474227) (689886967075607362777477283840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((552340887707 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-547170740069 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P04LogValue.hi) - (1 : Rat)) = N3.frac (-547170740069) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8264366584416087804331 : Int) * (-547170740069 : Int) * (5519095736604858902219818270720000 : Int) = (-4522019580196464526125478533438839 : Int) * 5019588331019675845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4522019580196464526125478533438839) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (815999613497 : Int) * (4311793544222546017359233024 : Int) = (913753767916421763032734375 : Int) * 1003917666203935169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082P04AtanValue.hi) = N3.frac (913753767916421763032734375) (4311793544222546017359233024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4522019580196464526125478533438839 : Int) * 4311793544222546017359233024 + (913753767916421763032734375 : Int) * 5519095736604858902219818270720000) * (5519095736604858902219818270720000 : Int) = (-3352414757263444669443578533438839 : Int) * 5519095736604858902219818270720000 * 4311793544222546017359233024 := rfl
  have hBridge77 : ((q11EdgeS002G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P04AtanValue.hi)) = N3.frac (-3352414757263444669443578533438839) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (689886967075607362777477283840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-667866474969 : Int) * 689886967075607362777477283840000 ≤ (-419051845553760479756878332474227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488318667392142633571617863630848 rfl
  have hInt80 : (-419051845553760479756878332474227 : Int) * 1099511627776 < ((-667866474969 : Int)+1) * 689886967075607362777477283840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201568299683464729205859420209151 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P04AtanValue.lo))) = N3.frac (-667866474969) 1099511627776 := root129_rdn_cert (-667866474969 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5519095736604858902219818270720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-667866473540 : Int)-1) * 5519095736604858902219818270720000 < (-3352414757263444669443578533438839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2440935430611283775818539189927935 rfl
  have hInt84 : (-3352414757263444669443578533438839 : Int) * 1099511627776 ≤ (-667866473540 : Int) * 5519095736604858902219818270720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3078160305993575126401279080792064 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P04AtanValue.hi))) = N3.frac (-667866473540) 1099511627776 := root129_rup_cert (-667866473540 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082P04.g.lo = N3.frac (-667866474969) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-667866474969 : Int) * 1099511627776 = (-667866474969 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P04AtanValue.lo))) = q11EdgeS002G001082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082P04.g.hi = N3.frac (-166966618385) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-667866473540 : Int) * 274877906944 = (-166966618385 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P04AtanValue.hi))) = q11EdgeS002G001082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082P04.l.lo = N3.frac (69042610855) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (69042610855 : Int) * 137438953472 = (69042610855 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P04LogValue.lo) = q11EdgeS002G001082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082P04.l.hi = N3.frac (552340887707) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (552340887707 : Int) * 1099511627776 = (552340887707 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P04LogValue.hi) = q11EdgeS002G001082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082P04.a.lo = N3.frac (101999951687) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (101999951687 : Int) * 68719476736 = (101999951687 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G001082P04AtanValue.lo = q11EdgeS002G001082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082P04.a.hi = N3.frac (815999613497) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (815999613497 : Int) * 549755813888 = (815999613497 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G001082P04AtanValue.hi = q11EdgeS002G001082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082P04_exact : edge (q11EdgeS002G001082X - pinnedEdge 4) q11EdgeS002G001082Y = q11EdgeS002G001082P04 := by
  rw [q11EdgeS002G001082P04U_exact]
  exact q11EdgeS002G001082P04AtU_exact

end Li2Lean.P0.Q11Data
end
