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
def q11EdgeS002G001082F02U : Rat := ((24578028660230034300581 : Rat) / 5019588331019675845000)
def q11EdgeS002G001082F02LogArgument : Rat := ((604593108656590385358801161082363789856937561 : Rat) / 25196267012908894844929516528876464025000000)
def q11EdgeS002G001082F02AtanArgument : Rat := ((24578028660230034300581 : Rat) / 716669961350000000000)
theorem q11EdgeS002G001082F02U_exact : q11EdgeS002G001082X + frequencyEdge 2 = q11EdgeS002G001082F02U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029057832680844688081 : Int) * 2 + (5 : Int) * 5019588331019675845000) * (5019588331019675845000 : Int) = (24578028660230034300581 : Int) * 5019588331019675845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G001082X + frequencyEdge 2) = N3.frac (24578028660230034300581) (5019588331019675845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G001082F02U = N3.frac (24578028660230034300581) (5019588331019675845000) := rfl
  have hInt9 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24578028660230034300581 : Int) * 5019588331019675845000 = (24578028660230034300581 : Int) * 5019588331019675845000 := rfl
  have hBridge12 : (q11EdgeS002G001082X + frequencyEdge 2) = q11EdgeS002G001082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G001082F02LogArgument_exact : q11EdgeS002G001082F02U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082F02LogArgument := by
  have hBridge1 : q11EdgeS002G001082F02U = N3.frac (24578028660230034300581) (5019588331019675845000) := rfl
  have hInt2 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24578028660230034300581 : Int) * (24578028660230034300581 : Int) * (25196267012908894844929516528876464025000000 : Int) = (604079492823088974864978661082363789856937561 : Int) * 5019588331019675845000 * 5019588331019675845000 := rfl
  have hBridge6 : (q11EdgeS002G001082F02U * q11EdgeS002G001082F02U) = N3.frac (604079492823088974864978661082363789856937561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F02U ^ 2) = (q11EdgeS002G001082F02U * q11EdgeS002G001082F02U) := pow_two q11EdgeS002G001082F02U
  have hBridge8 : (q11EdgeS002G001082F02U ^ 2) = N3.frac (604079492823088974864978661082363789856937561) (25196267012908894844929516528876464025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((604079492823088974864978661082363789856937561 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 25196267012908894844929516528876464025000000) * (25196267012908894844929516528876464025000000 : Int) = (604593108656590385358801161082363789856937561 : Int) * 25196267012908894844929516528876464025000000 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082F02U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (604593108656590385358801161082363789856937561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082F02LogArgument = N3.frac (604593108656590385358801161082363789856937561) (25196267012908894844929516528876464025000000) := rfl
  have hInt23 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (604593108656590385358801161082363789856937561 : Int) * 25196267012908894844929516528876464025000000 = (604593108656590385358801161082363789856937561 : Int) * 25196267012908894844929516528876464025000000 := rfl
  have hBridge26 : ((q11EdgeS002G001082F02U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082F02AtanArgument_exact : q11EdgeS002G001082F02U / q11EdgeS002G001082Y = q11EdgeS002G001082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G001082F02U = N3.frac (24578028660230034300581) (5019588331019675845000) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24578028660230034300581 : Int) * 1003917666203935169 * (716669961350000000000 : Int) = (24578028660230034300581 : Int) * 5019588331019675845000 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082F02U / q11EdgeS002G001082Y) = N3.frac (24578028660230034300581) (716669961350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082F02AtanArgument = N3.frac (24578028660230034300581) (716669961350000000000) := rfl
  have hInt10 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24578028660230034300581 : Int) * 716669961350000000000 = (24578028660230034300581 : Int) * 716669961350000000000 := rfl
  have hBridge13 : (q11EdgeS002G001082F02U / q11EdgeS002G001082Y) = q11EdgeS002G001082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082F02LogK : Int := 5
def q11EdgeS002G001082F02LogDown : Rat := ((103059220151 : Rat) / 137438953472)
def q11EdgeS002G001082F02LogUp : Rat := ((824473761209 : Rat) / 1099511627776)
def q11EdgeS002G001082F02LogY : Rat := ((-34379733321 : Rat) / 240498173623)
theorem q11EdgeS002G001082F02LogK_exact : logRed q11EdgeS002G001082F02LogArgument = q11EdgeS002G001082F02LogK := by
  have hBridge1 : q11EdgeS002G001082F02LogArgument = N3.frac (604593108656590385358801161082363789856937561) (25196267012908894844929516528876464025000000) := rfl
  have hInt2 : (25196267012908894844929516528876464025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12402696834962668981053938600698067337039959 : Int) * 604593108656590385358801161082363789856937561 + (297606984055755455174957216934173842914942017 : Int) * 25196267012908894844929516528876464025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082F02LogArgument.num = (604593108656590385358801161082363789856937561 : Int) ∧ q11EdgeS002G001082F02LogArgument.den = (25196267012908894844929516528876464025000000 : Nat) := N3.canonical hInt2 (-12402696834962668981053938600698067337039959) (297606984055755455174957216934173842914942017) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 604593108656590385358801161082363789856937561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (604593108656590385358801161082363789856937561 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 604593108656590385358801161082363789856937561 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25196267012908894844929516528876464025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25196267012908894844929516528876464025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25196267012908894844929516528876464025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (403140272206542317518872264462023424400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (604593108656590385358801161082363789856937561 : Int) * 1 * (403140272206542317518872264462023424400000000 : Int) = (604593108656590385358801161082363789856937561 : Int) * 25196267012908894844929516528876464025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G001082F02LogArgument / pow2z (4 : Int)) = N3.frac (604593108656590385358801161082363789856937561) (403140272206542317518872264462023424400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (403140272206542317518872264462023424400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403140272206542317518872264462023424399999999 rfl
  have hInt41 : (4 : Int) * 403140272206542317518872264462023424400000000 < (604593108656590385358801161082363789856937561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201218237143601886000914425398997671970812682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G001082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G001082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 604593108656590385358801161082363789856937561 : Int) - (Nat.log2 25196267012908894844929516528876464025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G001082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G001082F02LogDown_exact : rdn (q11EdgeS002G001082F02LogArgument / pow2z q11EdgeS002G001082F02LogK) = q11EdgeS002G001082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G001082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G001082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F02LogArgument = N3.frac (604593108656590385358801161082363789856937561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (806280544413084635037744528924046848800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (604593108656590385358801161082363789856937561 : Int) * 1 * (806280544413084635037744528924046848800000000 : Int) = (604593108656590385358801161082363789856937561 : Int) * 25196267012908894844929516528876464025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F02LogArgument / pow2z q11EdgeS002G001082F02LogK) = N3.frac (604593108656590385358801161082363789856937561) (806280544413084635037744528924046848800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (806280544413084635037744528924046848800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824473761208 : Int) * 806280544413084635037744528924046848800000000 ≤ (604593108656590385358801161082363789856937561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69951297123369622555541804865734511105294336 rfl
  have hInt18 : (604593108656590385358801161082363789856937561 : Int) * 1099511627776 < ((824473761208 : Int)+1) * 806280544413084635037744528924046848800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 736329247289715012482202724058312337694705663 rfl
  have hBridge19 : (rdn (q11EdgeS002G001082F02LogArgument / pow2z q11EdgeS002G001082F02LogK)) = N3.frac (824473761208) 1099511627776 := root129_rdn_cert (824473761208 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082F02LogDown = N3.frac (103059220151) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824473761208 : Int) * 137438953472 = (103059220151 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G001082F02LogArgument / pow2z q11EdgeS002G001082F02LogK)) = q11EdgeS002G001082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082F02LogUp_exact : rup (q11EdgeS002G001082F02LogArgument / pow2z q11EdgeS002G001082F02LogK) = q11EdgeS002G001082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G001082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G001082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F02LogArgument = N3.frac (604593108656590385358801161082363789856937561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (806280544413084635037744528924046848800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (604593108656590385358801161082363789856937561 : Int) * 1 * (806280544413084635037744528924046848800000000 : Int) = (604593108656590385358801161082363789856937561 : Int) * 25196267012908894844929516528876464025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F02LogArgument / pow2z q11EdgeS002G001082F02LogK) = N3.frac (604593108656590385358801161082363789856937561) (806280544413084635037744528924046848800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (806280544413084635037744528924046848800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824473761209 : Int)-1) * 806280544413084635037744528924046848800000000 < (604593108656590385358801161082363789856937561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69951297123369622555541804865734511105294335 rfl
  have hInt18 : (604593108656590385358801161082363789856937561 : Int) * 1099511627776 ≤ (824473761209 : Int) * 806280544413084635037744528924046848800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 736329247289715012482202724058312337694705664 rfl
  have hBridge19 : (rup (q11EdgeS002G001082F02LogArgument / pow2z q11EdgeS002G001082F02LogK)) = N3.frac (824473761209) 1099511627776 := root129_rup_cert (824473761209 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082F02LogUp = N3.frac (824473761209) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824473761209 : Int) * 1099511627776 = (824473761209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G001082F02LogArgument / pow2z q11EdgeS002G001082F02LogK)) = q11EdgeS002G001082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082F02LogY_exact : logCoordinate q11EdgeS002G001082F02LogDown = q11EdgeS002G001082F02LogY := by
  have hBridge1 : q11EdgeS002G001082F02LogDown = N3.frac (103059220151) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((103059220151 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-34379733321 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082F02LogDown - (1 : Rat)) = N3.frac (-34379733321) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((103059220151 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (240498173623 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082F02LogDown + (1 : Rat)) = N3.frac (240498173623) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34379733321 : Int) * 137438953472 * (240498173623 : Int) = (-34379733321 : Int) * 137438953472 * (240498173623 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082F02LogDown - (1 : Rat)) / (q11EdgeS002G001082F02LogDown + (1 : Rat))) = N3.frac (-34379733321) (240498173623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082F02LogDown = ((q11EdgeS002G001082F02LogDown - (1 : Rat)) / (q11EdgeS002G001082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082F02LogDown = N3.frac (-34379733321) (240498173623) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082F02LogY = N3.frac (-34379733321) (240498173623) := rfl
  have hInt23 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34379733321 : Int) * 240498173623 = (-34379733321 : Int) * 240498173623 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082F02LogDown = q11EdgeS002G001082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082F02LogH0 : Rat := ((250936248558534640759312586984804747029468186497601486486170189292747534198541666547959800398820351347514647541690828 : Rat) / 249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865)
def q11EdgeS002G001082F02LogH1 : Rat := ((4362401126549874105355090615654407280994457040416877783249482418690028141272207180249701877729 : Rat) / 12926359951595454347635648545122995740483557067483277624422516782231761984105730237071494207555)
def q11EdgeS002G001082F02LogH2 : Rat := ((15120139707975437307301785352951070513136526277442039335387059054341728 : Rat) / 74495737723221744587575172185566260719591698471506639507191594162305265)
def q11EdgeS002G001082F02LogH3 : Rat := ((37393994668251242373229814607770502796352291735 : Rat) / 257595253097160156082320287559201524115958517357)
def q11EdgeS002G001082F02LogH4 : Rat := ((646870781244992881608788 : Rat) / 5726097780083866641666771)
def q11EdgeS002G001082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082F02LogP1 : Rat := ((1181966063223077689041 : Rat) / 57839371515998652946129)
def q11EdgeS002G001082F02LogP2 : Rat := ((1397043774611060484767621686513873091499681 : Rat) / 3345392897365716312757406331937682131376084641)
def q11EdgeS002G001082F02LogP3 : Rat := ((1651258330427343814165008316222457000570786482164006178468695921 : Rat) / 193495422657718817110584862819652625245692723302614648070627517304689)
def q11EdgeS002G001082F02LogP4 : Rat := ((1951731308179519567937450343907613149380893509691333569449308349531771521217623101761 : Rat) / 11191653637744982119165063675431165143275806984834006601231616261672521198359939599196098881)
def q11EdgeS002G001082F02LogP5 : Rat := ((2306880170798174150804144219227602771457366624042231528323394497867313263958488409166341996926778257501201 : Rat) / 647318212631909825494809486041185155124366818411921595454012346637139396518273203850608717800542450302514250181649)
def q11EdgeS002G001082F02LogP6 : Rat := ((2726654073805698966010506688868309672938325305221833767413700464767142536869509186388940792291514210326585581514475742362038241 : Rat) / 37440478589489244580900919777548568546573764295461404269118911076938773975366421367846512847772494634797068737826987169568144147261386721)
theorem q11EdgeS002G001082F02LogH6_exact : hsum (q11EdgeS002G001082F02LogY ^ 2) 6 0 = q11EdgeS002G001082F02LogH6 := by
  have hBridge1 : q11EdgeS002G001082F02LogY = N3.frac (-34379733321) (240498173623) := rfl
  have hInt2 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34379733321 : Int) * (-34379733321 : Int) * (57839371515998652946129 : Int) = (1181966063223077689041 : Int) * 240498173623 * 240498173623 := rfl
  have hBridge6 : (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) = N3.frac (1181966063223077689041) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F02LogY ^ 2) = (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) := pow_two q11EdgeS002G001082F02LogY
  have hBridge8 : (q11EdgeS002G001082F02LogY ^ 2) = N3.frac (1181966063223077689041) (57839371515998652946129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082F02LogH5_exact : hsum (q11EdgeS002G001082F02LogY ^ 2) 5 1 = q11EdgeS002G001082F02LogH5 := by
  have hBridge1 : q11EdgeS002G001082F02LogY = N3.frac (-34379733321) (240498173623) := rfl
  have hInt2 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34379733321 : Int) * (-34379733321 : Int) * (57839371515998652946129 : Int) = (1181966063223077689041 : Int) * 240498173623 * 240498173623 := rfl
  have hBridge6 : (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) = N3.frac (1181966063223077689041) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F02LogY ^ 2) = (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) := pow_two q11EdgeS002G001082F02LogY
  have hBridge8 : (q11EdgeS002G001082F02LogY ^ 2) = N3.frac (1181966063223077689041) (57839371515998652946129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1181966063223077689041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57839371515998652946129 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH6)) = q11EdgeS002G001082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F02LogY ^ 2) 5 0 q11EdgeS002G001082F02LogH6 q11EdgeS002G001082F02LogH5 q11EdgeS002G001082F02LogH6_exact hBridge32
theorem q11EdgeS002G001082F02LogH4_exact : hsum (q11EdgeS002G001082F02LogY ^ 2) 4 2 = q11EdgeS002G001082F02LogH4 := by
  have hBridge1 : q11EdgeS002G001082F02LogY = N3.frac (-34379733321) (240498173623) := rfl
  have hInt2 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34379733321 : Int) * (-34379733321 : Int) * (57839371515998652946129 : Int) = (1181966063223077689041 : Int) * 240498173623 * 240498173623 := rfl
  have hBridge6 : (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) = N3.frac (1181966063223077689041) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F02LogY ^ 2) = (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) := pow_two q11EdgeS002G001082F02LogY
  have hBridge8 : (q11EdgeS002G001082F02LogY ^ 2) = N3.frac (1181966063223077689041) (57839371515998652946129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F02LogH4 = N3.frac (646870781244992881608788) (5726097780083866641666771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (636233086675985182407419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1181966063223077689041 : Int) * (1 : Int) * (636233086675985182407419 : Int) = (1181966063223077689041 : Int) * 57839371515998652946129 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH5) = N3.frac (1181966063223077689041) (636233086675985182407419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (636233086675985182407419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5726097780083866641666771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 636233086675985182407419 + (1181966063223077689041 : Int) * 9) * (5726097780083866641666771 : Int) = (646870781244992881608788 : Int) * 9 * 636233086675985182407419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH5)) = N3.frac (646870781244992881608788) (5726097780083866641666771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5726097780083866641666771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5726097780083866641666771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (646870781244992881608788 : Int) * 5726097780083866641666771 = (646870781244992881608788 : Int) * 5726097780083866641666771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH5)) = q11EdgeS002G001082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F02LogY ^ 2) 4 1 q11EdgeS002G001082F02LogH5 q11EdgeS002G001082F02LogH4 q11EdgeS002G001082F02LogH5_exact hBridge32
theorem q11EdgeS002G001082F02LogH3_exact : hsum (q11EdgeS002G001082F02LogY ^ 2) 3 3 = q11EdgeS002G001082F02LogH3 := by
  have hBridge1 : q11EdgeS002G001082F02LogY = N3.frac (-34379733321) (240498173623) := rfl
  have hInt2 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34379733321 : Int) * (-34379733321 : Int) * (57839371515998652946129 : Int) = (1181966063223077689041 : Int) * 240498173623 * 240498173623 := rfl
  have hBridge6 : (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) = N3.frac (1181966063223077689041) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F02LogY ^ 2) = (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) := pow_two q11EdgeS002G001082F02LogY
  have hBridge8 : (q11EdgeS002G001082F02LogY ^ 2) = N3.frac (1181966063223077689041) (57839371515998652946129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F02LogH3 = N3.frac (37393994668251242373229814607770502796352291735) (257595253097160156082320287559201524115958517357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F02LogH4 = N3.frac (646870781244992881608788) (5726097780083866641666771) := rfl
  have hInt19 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5726097780083866641666771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36799321871022879440331469651314503445136931051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1181966063223077689041 : Int) * (646870781244992881608788 : Int) * (36799321871022879440331469651314503445136931051 : Int) = (84953256746908990414049279493714193030765812 : Int) * 57839371515998652946129 * 5726097780083866641666771 := rfl
  have hBridge23 : ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH4) = N3.frac (84953256746908990414049279493714193030765812) (36799321871022879440331469651314503445136931051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36799321871022879440331469651314503445136931051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (257595253097160156082320287559201524115958517357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36799321871022879440331469651314503445136931051 + (84953256746908990414049279493714193030765812 : Int) * 7) * (257595253097160156082320287559201524115958517357 : Int) = (37393994668251242373229814607770502796352291735 : Int) * 7 * 36799321871022879440331469651314503445136931051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH4)) = N3.frac (37393994668251242373229814607770502796352291735) (257595253097160156082320287559201524115958517357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (257595253097160156082320287559201524115958517357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (257595253097160156082320287559201524115958517357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37393994668251242373229814607770502796352291735 : Int) * 257595253097160156082320287559201524115958517357 = (37393994668251242373229814607770502796352291735 : Int) * 257595253097160156082320287559201524115958517357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH4)) = q11EdgeS002G001082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F02LogY ^ 2) 3 2 q11EdgeS002G001082F02LogH4 q11EdgeS002G001082F02LogH3 q11EdgeS002G001082F02LogH4_exact hBridge32
theorem q11EdgeS002G001082F02LogH2_exact : hsum (q11EdgeS002G001082F02LogY ^ 2) 2 4 = q11EdgeS002G001082F02LogH2 := by
  have hBridge1 : q11EdgeS002G001082F02LogY = N3.frac (-34379733321) (240498173623) := rfl
  have hInt2 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34379733321 : Int) * (-34379733321 : Int) * (57839371515998652946129 : Int) = (1181966063223077689041 : Int) * 240498173623 * 240498173623 := rfl
  have hBridge6 : (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) = N3.frac (1181966063223077689041) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F02LogY ^ 2) = (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) := pow_two q11EdgeS002G001082F02LogY
  have hBridge8 : (q11EdgeS002G001082F02LogY ^ 2) = N3.frac (1181966063223077689041) (57839371515998652946129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F02LogH2 = N3.frac (15120139707975437307301785352951070513136526277442039335387059054341728) (74495737723221744587575172185566260719591698471506639507191594162305265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F02LogH3 = N3.frac (37393994668251242373229814607770502796352291735) (257595253097160156082320287559201524115958517357) := rfl
  have hInt19 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (257595253097160156082320287559201524115958517357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14899147544644348917515034437113252143918339694301327901438318832461053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1181966063223077689041 : Int) * (37393994668251242373229814607770502796352291735 : Int) * (14899147544644348917515034437113252143918339694301327901438318832461053 : Int) = (44198432666217677957350183167563673843637316628142286789748044376135 : Int) * 57839371515998652946129 * 257595253097160156082320287559201524115958517357 := rfl
  have hBridge23 : ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH3) = N3.frac (44198432666217677957350183167563673843637316628142286789748044376135) (14899147544644348917515034437113252143918339694301327901438318832461053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14899147544644348917515034437113252143918339694301327901438318832461053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (74495737723221744587575172185566260719591698471506639507191594162305265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14899147544644348917515034437113252143918339694301327901438318832461053 + (44198432666217677957350183167563673843637316628142286789748044376135 : Int) * 5) * (74495737723221744587575172185566260719591698471506639507191594162305265 : Int) = (15120139707975437307301785352951070513136526277442039335387059054341728 : Int) * 5 * 14899147544644348917515034437113252143918339694301327901438318832461053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH3)) = N3.frac (15120139707975437307301785352951070513136526277442039335387059054341728) (74495737723221744587575172185566260719591698471506639507191594162305265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74495737723221744587575172185566260719591698471506639507191594162305265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74495737723221744587575172185566260719591698471506639507191594162305265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15120139707975437307301785352951070513136526277442039335387059054341728 : Int) * 74495737723221744587575172185566260719591698471506639507191594162305265 = (15120139707975437307301785352951070513136526277442039335387059054341728 : Int) * 74495737723221744587575172185566260719591698471506639507191594162305265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH3)) = q11EdgeS002G001082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F02LogY ^ 2) 2 3 q11EdgeS002G001082F02LogH3 q11EdgeS002G001082F02LogH2 q11EdgeS002G001082F02LogH3_exact hBridge32
theorem q11EdgeS002G001082F02LogH1_exact : hsum (q11EdgeS002G001082F02LogY ^ 2) 1 5 = q11EdgeS002G001082F02LogH1 := by
  have hBridge1 : q11EdgeS002G001082F02LogY = N3.frac (-34379733321) (240498173623) := rfl
  have hInt2 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34379733321 : Int) * (-34379733321 : Int) * (57839371515998652946129 : Int) = (1181966063223077689041 : Int) * 240498173623 * 240498173623 := rfl
  have hBridge6 : (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) = N3.frac (1181966063223077689041) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F02LogY ^ 2) = (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) := pow_two q11EdgeS002G001082F02LogY
  have hBridge8 : (q11EdgeS002G001082F02LogY ^ 2) = N3.frac (1181966063223077689041) (57839371515998652946129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F02LogH1 = N3.frac (4362401126549874105355090615654407280994457040416877783249482418690028141272207180249701877729) (12926359951595454347635648545122995740483557067483277624422516782231761984105730237071494207555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F02LogH2 = N3.frac (15120139707975437307301785352951070513136526277442039335387059054341728) (74495737723221744587575172185566260719591698471506639507191594162305265) := rfl
  have hInt19 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74495737723221744587575172185566260719591698471506639507191594162305265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4308786650531818115878549515040998580161185689161092541474172260743920661368576745690498069185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1181966063223077689041 : Int) * (15120139707975437307301785352951070513136526277442039335387059054341728 : Int) * (4308786650531818115878549515040998580161185689161092541474172260743920661368576745690498069185 : Int) = (17871492006018663158847033537802900277757117085261747258436719315369159967876811519734602848 : Int) * 57839371515998652946129 * 74495737723221744587575172185566260719591698471506639507191594162305265 := rfl
  have hBridge23 : ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH2) = N3.frac (17871492006018663158847033537802900277757117085261747258436719315369159967876811519734602848) (4308786650531818115878549515040998580161185689161092541474172260743920661368576745690498069185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4308786650531818115878549515040998580161185689161092541474172260743920661368576745690498069185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12926359951595454347635648545122995740483557067483277624422516782231761984105730237071494207555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4308786650531818115878549515040998580161185689161092541474172260743920661368576745690498069185 + (17871492006018663158847033537802900277757117085261747258436719315369159967876811519734602848 : Int) * 3) * (12926359951595454347635648545122995740483557067483277624422516782231761984105730237071494207555 : Int) = (4362401126549874105355090615654407280994457040416877783249482418690028141272207180249701877729 : Int) * 3 * 4308786650531818115878549515040998580161185689161092541474172260743920661368576745690498069185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH2)) = N3.frac (4362401126549874105355090615654407280994457040416877783249482418690028141272207180249701877729) (12926359951595454347635648545122995740483557067483277624422516782231761984105730237071494207555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12926359951595454347635648545122995740483557067483277624422516782231761984105730237071494207555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12926359951595454347635648545122995740483557067483277624422516782231761984105730237071494207555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4362401126549874105355090615654407280994457040416877783249482418690028141272207180249701877729 : Int) * 12926359951595454347635648545122995740483557067483277624422516782231761984105730237071494207555 = (4362401126549874105355090615654407280994457040416877783249482418690028141272207180249701877729 : Int) * 12926359951595454347635648545122995740483557067483277624422516782231761984105730237071494207555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH2)) = q11EdgeS002G001082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F02LogY ^ 2) 1 4 q11EdgeS002G001082F02LogH2 q11EdgeS002G001082F02LogH1 q11EdgeS002G001082F02LogH2_exact hBridge32
theorem q11EdgeS002G001082F02LogH0_exact : hsum (q11EdgeS002G001082F02LogY ^ 2) 0 6 = q11EdgeS002G001082F02LogH0 := by
  have hBridge1 : q11EdgeS002G001082F02LogY = N3.frac (-34379733321) (240498173623) := rfl
  have hInt2 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34379733321 : Int) * (-34379733321 : Int) * (57839371515998652946129 : Int) = (1181966063223077689041 : Int) * 240498173623 * 240498173623 := rfl
  have hBridge6 : (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) = N3.frac (1181966063223077689041) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F02LogY ^ 2) = (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) := pow_two q11EdgeS002G001082F02LogY
  have hBridge8 : (q11EdgeS002G001082F02LogY ^ 2) = N3.frac (1181966063223077689041) (57839371515998652946129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F02LogH0 = N3.frac (250936248558534640759312586984804747029468186497601486486170189292747534198541666547959800398820351347514647541690828) (249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F02LogH1 = N3.frac (4362401126549874105355090615654407280994457040416877783249482418690028141272207180249701877729) (12926359951595454347635648545122995740483557067483277624422516782231761984105730237071494207555) := rfl
  have hInt19 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12926359951595454347635648545122995740483557067483277624422516782231761984105730237071494207555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1181966063223077689041 : Int) * (4362401126549874105355090615654407280994457040416877783249482418690028141272207180249701877729 : Int) * (249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865 : Int) = (1718736695249357943810934858948462306586961409011672236375435837448866539006483065475444045611507981046661221755963 : Int) * 57839371515998652946129 * 12926359951595454347635648545122995740483557067483277624422516782231761984105730237071494207555 := rfl
  have hBridge23 : ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH1) = N3.frac (1718736695249357943810934858948462306586961409011672236375435837448866539006483065475444045611507981046661221755963) (249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865 + (1718736695249357943810934858948462306586961409011672236375435837448866539006483065475444045611507981046661221755963 : Int) * 1) * (249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865 : Int) = (250936248558534640759312586984804747029468186497601486486170189292747534198541666547959800398820351347514647541690828 : Int) * 1 * 249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH1)) = N3.frac (250936248558534640759312586984804747029468186497601486486170189292747534198541666547959800398820351347514647541690828) (249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (250936248558534640759312586984804747029468186497601486486170189292747534198541666547959800398820351347514647541690828 : Int) * 249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865 = (250936248558534640759312586984804747029468186497601486486170189292747534198541666547959800398820351347514647541690828 : Int) * 249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082F02LogY ^ 2) * q11EdgeS002G001082F02LogH1)) = q11EdgeS002G001082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F02LogY ^ 2) 0 5 q11EdgeS002G001082F02LogH1 q11EdgeS002G001082F02LogH0 q11EdgeS002G001082F02LogH1_exact hBridge32
theorem q11EdgeS002G001082F02LogP0_exact : (q11EdgeS002G001082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082F02LogP0 := by
  have hBridge1 : q11EdgeS002G001082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082F02LogP1_exact : (q11EdgeS002G001082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082F02LogP1 := by
  have hBridge1 : q11EdgeS002G001082F02LogP1 = N3.frac (1181966063223077689041) (57839371515998652946129) := rfl
  have hBridge2 : q11EdgeS002G001082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082F02LogY = N3.frac (-34379733321) (240498173623) := rfl
  have hInt4 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34379733321 : Int) * (-34379733321 : Int) * (57839371515998652946129 : Int) = (1181966063223077689041 : Int) * 240498173623 * 240498173623 := rfl
  have hBridge8 : (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) = N3.frac (1181966063223077689041) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F02LogY ^ 2) = (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) := pow_two q11EdgeS002G001082F02LogY
  have hBridge10 : (q11EdgeS002G001082F02LogY ^ 2) = N3.frac (1181966063223077689041) (57839371515998652946129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1181966063223077689041 : Int) * (57839371515998652946129 : Int) = (1181966063223077689041 : Int) * 1 * 57839371515998652946129 := rfl
  have hBridge15 : (q11EdgeS002G001082F02LogP0 * (q11EdgeS002G001082F02LogY ^ 2)) = N3.frac (1181966063223077689041) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1181966063223077689041 : Int) * 57839371515998652946129 = (1181966063223077689041 : Int) * 57839371515998652946129 := rfl
  have hBridge19 : (q11EdgeS002G001082F02LogP0 * (q11EdgeS002G001082F02LogY ^ 2)) = q11EdgeS002G001082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F02LogY ^ 2) 0 q11EdgeS002G001082F02LogP0 q11EdgeS002G001082F02LogP1 q11EdgeS002G001082F02LogP0_exact hBridge19
theorem q11EdgeS002G001082F02LogP2_exact : (q11EdgeS002G001082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082F02LogP2 := by
  have hBridge1 : q11EdgeS002G001082F02LogP2 = N3.frac (1397043774611060484767621686513873091499681) (3345392897365716312757406331937682131376084641) := rfl
  have hBridge2 : q11EdgeS002G001082F02LogP1 = N3.frac (1181966063223077689041) (57839371515998652946129) := rfl
  have hBridge3 : q11EdgeS002G001082F02LogY = N3.frac (-34379733321) (240498173623) := rfl
  have hInt4 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34379733321 : Int) * (-34379733321 : Int) * (57839371515998652946129 : Int) = (1181966063223077689041 : Int) * 240498173623 * 240498173623 := rfl
  have hBridge8 : (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) = N3.frac (1181966063223077689041) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F02LogY ^ 2) = (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) := pow_two q11EdgeS002G001082F02LogY
  have hBridge10 : (q11EdgeS002G001082F02LogY ^ 2) = N3.frac (1181966063223077689041) (57839371515998652946129) := hBridge9.trans hBridge8
  have hInt11 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3345392897365716312757406331937682131376084641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1181966063223077689041 : Int) * (1181966063223077689041 : Int) * (3345392897365716312757406331937682131376084641 : Int) = (1397043774611060484767621686513873091499681 : Int) * 57839371515998652946129 * 57839371515998652946129 := rfl
  have hBridge15 : (q11EdgeS002G001082F02LogP1 * (q11EdgeS002G001082F02LogY ^ 2)) = N3.frac (1397043774611060484767621686513873091499681) (3345392897365716312757406331937682131376084641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3345392897365716312757406331937682131376084641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3345392897365716312757406331937682131376084641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1397043774611060484767621686513873091499681 : Int) * 3345392897365716312757406331937682131376084641 = (1397043774611060484767621686513873091499681 : Int) * 3345392897365716312757406331937682131376084641 := rfl
  have hBridge19 : (q11EdgeS002G001082F02LogP1 * (q11EdgeS002G001082F02LogY ^ 2)) = q11EdgeS002G001082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F02LogY ^ 2) 1 q11EdgeS002G001082F02LogP1 q11EdgeS002G001082F02LogP2 q11EdgeS002G001082F02LogP1_exact hBridge19
theorem q11EdgeS002G001082F02LogP3_exact : (q11EdgeS002G001082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082F02LogP3 := by
  have hBridge1 : q11EdgeS002G001082F02LogP3 = N3.frac (1651258330427343814165008316222457000570786482164006178468695921) (193495422657718817110584862819652625245692723302614648070627517304689) := rfl
  have hBridge2 : q11EdgeS002G001082F02LogP2 = N3.frac (1397043774611060484767621686513873091499681) (3345392897365716312757406331937682131376084641) := rfl
  have hBridge3 : q11EdgeS002G001082F02LogY = N3.frac (-34379733321) (240498173623) := rfl
  have hInt4 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34379733321 : Int) * (-34379733321 : Int) * (57839371515998652946129 : Int) = (1181966063223077689041 : Int) * 240498173623 * 240498173623 := rfl
  have hBridge8 : (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) = N3.frac (1181966063223077689041) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F02LogY ^ 2) = (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) := pow_two q11EdgeS002G001082F02LogY
  have hBridge10 : (q11EdgeS002G001082F02LogY ^ 2) = N3.frac (1181966063223077689041) (57839371515998652946129) := hBridge9.trans hBridge8
  have hInt11 : (3345392897365716312757406331937682131376084641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (193495422657718817110584862819652625245692723302614648070627517304689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1397043774611060484767621686513873091499681 : Int) * (1181966063223077689041 : Int) * (193495422657718817110584862819652625245692723302614648070627517304689 : Int) = (1651258330427343814165008316222457000570786482164006178468695921 : Int) * 3345392897365716312757406331937682131376084641 * 57839371515998652946129 := rfl
  have hBridge15 : (q11EdgeS002G001082F02LogP2 * (q11EdgeS002G001082F02LogY ^ 2)) = N3.frac (1651258330427343814165008316222457000570786482164006178468695921) (193495422657718817110584862819652625245692723302614648070627517304689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (193495422657718817110584862819652625245692723302614648070627517304689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (193495422657718817110584862819652625245692723302614648070627517304689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1651258330427343814165008316222457000570786482164006178468695921 : Int) * 193495422657718817110584862819652625245692723302614648070627517304689 = (1651258330427343814165008316222457000570786482164006178468695921 : Int) * 193495422657718817110584862819652625245692723302614648070627517304689 := rfl
  have hBridge19 : (q11EdgeS002G001082F02LogP2 * (q11EdgeS002G001082F02LogY ^ 2)) = q11EdgeS002G001082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F02LogY ^ 2) 2 q11EdgeS002G001082F02LogP2 q11EdgeS002G001082F02LogP3 q11EdgeS002G001082F02LogP2_exact hBridge19
theorem q11EdgeS002G001082F02LogP4_exact : (q11EdgeS002G001082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082F02LogP4 := by
  have hBridge1 : q11EdgeS002G001082F02LogP4 = N3.frac (1951731308179519567937450343907613149380893509691333569449308349531771521217623101761) (11191653637744982119165063675431165143275806984834006601231616261672521198359939599196098881) := rfl
  have hBridge2 : q11EdgeS002G001082F02LogP3 = N3.frac (1651258330427343814165008316222457000570786482164006178468695921) (193495422657718817110584862819652625245692723302614648070627517304689) := rfl
  have hBridge3 : q11EdgeS002G001082F02LogY = N3.frac (-34379733321) (240498173623) := rfl
  have hInt4 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34379733321 : Int) * (-34379733321 : Int) * (57839371515998652946129 : Int) = (1181966063223077689041 : Int) * 240498173623 * 240498173623 := rfl
  have hBridge8 : (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) = N3.frac (1181966063223077689041) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F02LogY ^ 2) = (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) := pow_two q11EdgeS002G001082F02LogY
  have hBridge10 : (q11EdgeS002G001082F02LogY ^ 2) = N3.frac (1181966063223077689041) (57839371515998652946129) := hBridge9.trans hBridge8
  have hInt11 : (193495422657718817110584862819652625245692723302614648070627517304689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11191653637744982119165063675431165143275806984834006601231616261672521198359939599196098881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1651258330427343814165008316222457000570786482164006178468695921 : Int) * (1181966063223077689041 : Int) * (11191653637744982119165063675431165143275806984834006601231616261672521198359939599196098881 : Int) = (1951731308179519567937450343907613149380893509691333569449308349531771521217623101761 : Int) * 193495422657718817110584862819652625245692723302614648070627517304689 * 57839371515998652946129 := rfl
  have hBridge15 : (q11EdgeS002G001082F02LogP3 * (q11EdgeS002G001082F02LogY ^ 2)) = N3.frac (1951731308179519567937450343907613149380893509691333569449308349531771521217623101761) (11191653637744982119165063675431165143275806984834006601231616261672521198359939599196098881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11191653637744982119165063675431165143275806984834006601231616261672521198359939599196098881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11191653637744982119165063675431165143275806984834006601231616261672521198359939599196098881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1951731308179519567937450343907613149380893509691333569449308349531771521217623101761 : Int) * 11191653637744982119165063675431165143275806984834006601231616261672521198359939599196098881 = (1951731308179519567937450343907613149380893509691333569449308349531771521217623101761 : Int) * 11191653637744982119165063675431165143275806984834006601231616261672521198359939599196098881 := rfl
  have hBridge19 : (q11EdgeS002G001082F02LogP3 * (q11EdgeS002G001082F02LogY ^ 2)) = q11EdgeS002G001082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F02LogY ^ 2) 3 q11EdgeS002G001082F02LogP3 q11EdgeS002G001082F02LogP4 q11EdgeS002G001082F02LogP3_exact hBridge19
theorem q11EdgeS002G001082F02LogP5_exact : (q11EdgeS002G001082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082F02LogP5 := by
  have hBridge1 : q11EdgeS002G001082F02LogP5 = N3.frac (2306880170798174150804144219227602771457366624042231528323394497867313263958488409166341996926778257501201) (647318212631909825494809486041185155124366818411921595454012346637139396518273203850608717800542450302514250181649) := rfl
  have hBridge2 : q11EdgeS002G001082F02LogP4 = N3.frac (1951731308179519567937450343907613149380893509691333569449308349531771521217623101761) (11191653637744982119165063675431165143275806984834006601231616261672521198359939599196098881) := rfl
  have hBridge3 : q11EdgeS002G001082F02LogY = N3.frac (-34379733321) (240498173623) := rfl
  have hInt4 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34379733321 : Int) * (-34379733321 : Int) * (57839371515998652946129 : Int) = (1181966063223077689041 : Int) * 240498173623 * 240498173623 := rfl
  have hBridge8 : (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) = N3.frac (1181966063223077689041) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F02LogY ^ 2) = (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) := pow_two q11EdgeS002G001082F02LogY
  have hBridge10 : (q11EdgeS002G001082F02LogY ^ 2) = N3.frac (1181966063223077689041) (57839371515998652946129) := hBridge9.trans hBridge8
  have hInt11 : (11191653637744982119165063675431165143275806984834006601231616261672521198359939599196098881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (647318212631909825494809486041185155124366818411921595454012346637139396518273203850608717800542450302514250181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1951731308179519567937450343907613149380893509691333569449308349531771521217623101761 : Int) * (1181966063223077689041 : Int) * (647318212631909825494809486041185155124366818411921595454012346637139396518273203850608717800542450302514250181649 : Int) = (2306880170798174150804144219227602771457366624042231528323394497867313263958488409166341996926778257501201 : Int) * 11191653637744982119165063675431165143275806984834006601231616261672521198359939599196098881 * 57839371515998652946129 := rfl
  have hBridge15 : (q11EdgeS002G001082F02LogP4 * (q11EdgeS002G001082F02LogY ^ 2)) = N3.frac (2306880170798174150804144219227602771457366624042231528323394497867313263958488409166341996926778257501201) (647318212631909825494809486041185155124366818411921595454012346637139396518273203850608717800542450302514250181649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (647318212631909825494809486041185155124366818411921595454012346637139396518273203850608717800542450302514250181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (647318212631909825494809486041185155124366818411921595454012346637139396518273203850608717800542450302514250181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2306880170798174150804144219227602771457366624042231528323394497867313263958488409166341996926778257501201 : Int) * 647318212631909825494809486041185155124366818411921595454012346637139396518273203850608717800542450302514250181649 = (2306880170798174150804144219227602771457366624042231528323394497867313263958488409166341996926778257501201 : Int) * 647318212631909825494809486041185155124366818411921595454012346637139396518273203850608717800542450302514250181649 := rfl
  have hBridge19 : (q11EdgeS002G001082F02LogP4 * (q11EdgeS002G001082F02LogY ^ 2)) = q11EdgeS002G001082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F02LogY ^ 2) 4 q11EdgeS002G001082F02LogP4 q11EdgeS002G001082F02LogP5 q11EdgeS002G001082F02LogP4_exact hBridge19
theorem q11EdgeS002G001082F02LogP6_exact : (q11EdgeS002G001082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082F02LogP6 := by
  have hBridge1 : q11EdgeS002G001082F02LogP6 = N3.frac (2726654073805698966010506688868309672938325305221833767413700464767142536869509186388940792291514210326585581514475742362038241) (37440478589489244580900919777548568546573764295461404269118911076938773975366421367846512847772494634797068737826987169568144147261386721) := rfl
  have hBridge2 : q11EdgeS002G001082F02LogP5 = N3.frac (2306880170798174150804144219227602771457366624042231528323394497867313263958488409166341996926778257501201) (647318212631909825494809486041185155124366818411921595454012346637139396518273203850608717800542450302514250181649) := rfl
  have hBridge3 : q11EdgeS002G001082F02LogY = N3.frac (-34379733321) (240498173623) := rfl
  have hInt4 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34379733321 : Int) * (-34379733321 : Int) * (57839371515998652946129 : Int) = (1181966063223077689041 : Int) * 240498173623 * 240498173623 := rfl
  have hBridge8 : (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) = N3.frac (1181966063223077689041) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F02LogY ^ 2) = (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) := pow_two q11EdgeS002G001082F02LogY
  have hBridge10 : (q11EdgeS002G001082F02LogY ^ 2) = N3.frac (1181966063223077689041) (57839371515998652946129) := hBridge9.trans hBridge8
  have hInt11 : (647318212631909825494809486041185155124366818411921595454012346637139396518273203850608717800542450302514250181649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37440478589489244580900919777548568546573764295461404269118911076938773975366421367846512847772494634797068737826987169568144147261386721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2306880170798174150804144219227602771457366624042231528323394497867313263958488409166341996926778257501201 : Int) * (1181966063223077689041 : Int) * (37440478589489244580900919777548568546573764295461404269118911076938773975366421367846512847772494634797068737826987169568144147261386721 : Int) = (2726654073805698966010506688868309672938325305221833767413700464767142536869509186388940792291514210326585581514475742362038241 : Int) * 647318212631909825494809486041185155124366818411921595454012346637139396518273203850608717800542450302514250181649 * 57839371515998652946129 := rfl
  have hBridge15 : (q11EdgeS002G001082F02LogP5 * (q11EdgeS002G001082F02LogY ^ 2)) = N3.frac (2726654073805698966010506688868309672938325305221833767413700464767142536869509186388940792291514210326585581514475742362038241) (37440478589489244580900919777548568546573764295461404269118911076938773975366421367846512847772494634797068737826987169568144147261386721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37440478589489244580900919777548568546573764295461404269118911076938773975366421367846512847772494634797068737826987169568144147261386721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37440478589489244580900919777548568546573764295461404269118911076938773975366421367846512847772494634797068737826987169568144147261386721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2726654073805698966010506688868309672938325305221833767413700464767142536869509186388940792291514210326585581514475742362038241 : Int) * 37440478589489244580900919777548568546573764295461404269118911076938773975366421367846512847772494634797068737826987169568144147261386721 = (2726654073805698966010506688868309672938325305221833767413700464767142536869509186388940792291514210326585581514475742362038241 : Int) * 37440478589489244580900919777548568546573764295461404269118911076938773975366421367846512847772494634797068737826987169568144147261386721 := rfl
  have hBridge19 : (q11EdgeS002G001082F02LogP5 * (q11EdgeS002G001082F02LogY ^ 2)) = q11EdgeS002G001082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F02LogY ^ 2) 5 q11EdgeS002G001082F02LogP5 q11EdgeS002G001082F02LogP6 q11EdgeS002G001082F02LogP5_exact hBridge19
def q11EdgeS002G001082F02LogPositive : QI := ⟨((3494093839957 : Rat) / 1099511627776), ((1747046920003 : Rat) / 549755813888)⟩
theorem q11EdgeS002G001082F02LogPositive_exact : logPos q11EdgeS002G001082F02LogArgument q11EdgeS002G001082F02LogK = q11EdgeS002G001082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082F02LogArgument q11EdgeS002G001082F02LogK q11EdgeS002G001082F02LogDown q11EdgeS002G001082F02LogUp q11EdgeS002G001082F02LogY q11EdgeS002G001082F02LogH0 q11EdgeS002G001082F02LogP6 q11EdgeS002G001082F02LogPositive
    q11EdgeS002G001082F02LogDown_exact q11EdgeS002G001082F02LogUp_exact q11EdgeS002G001082F02LogY_exact q11EdgeS002G001082F02LogH0_exact q11EdgeS002G001082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F02LogDown = N3.frac (103059220151) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G001082F02LogUp = N3.frac (824473761209) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082F02LogY = N3.frac (-34379733321) (240498173623) := rfl
  have hBridge7 : q11EdgeS002G001082F02LogH0 = N3.frac (250936248558534640759312586984804747029468186497601486486170189292747534198541666547959800398820351347514647541690828) (249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865) := rfl
  have hBridge8 : q11EdgeS002G001082F02LogP6 = N3.frac (2726654073805698966010506688868309672938325305221833767413700464767142536869509186388940792291514210326585581514475742362038241) (37440478589489244580900919777548568546573764295461404269118911076938773975366421367846512847772494634797068737826987169568144147261386721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (103059220151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103059220150 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (240498173623 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240498173622 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34379733321 : Int) * 1 < (0 : Int) * 240498173623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34379733320 rfl
  have hBridge16 : q11EdgeS002G001082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G001082F02LogY) = N3.frac (34379733321) (240498173623) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34379733321) (240498173623))
  have hInt18 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59936356437988446185743174608807531810829211312162616703676458108606898144103467608647684513615423525127829590242883988821065895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34379733321 : Int) * (250936248558534640759312586984804747029468186497601486486170189292747534198541666547959800398820351347514647541690828 : Int) * (59936356437988446185743174608807531810829211312162616703676458108606898144103467608647684513615423525127829590242883988821065895 : Int) = (-8627121306014591607845703687816202682127983180241032111527716462504749825126189963025764594339833122315076578624638896071679788 : Int) * 240498173623 * 249217511863285282815501652125856284722881225088589814249794753455298667659535183482484356353208843366467986319934865 := rfl
  have hBridge22 : (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogH0) = N3.frac (-8627121306014591607845703687816202682127983180241032111527716462504749825126189963025764594339833122315076578624638896071679788) (59936356437988446185743174608807531810829211312162616703676458108606898144103467608647684513615423525127829590242883988821065895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59936356437988446185743174608807531810829211312162616703676458108606898144103467608647684513615423525127829590242883988821065895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59936356437988446185743174608807531810829211312162616703676458108606898144103467608647684513615423525127829590242883988821065895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8627121306014591607845703687816202682127983180241032111527716462504749825126189963025764594339833122315076578624638896071679788 : Int) * (59936356437988446185743174608807531810829211312162616703676458108606898144103467608647684513615423525127829590242883988821065895 : Int) = (-17254242612029183215691407375632405364255966360482064223055432925009499650252379926051529188679666244630153157249277792143359576 : Int) * 1 * 59936356437988446185743174608807531810829211312162616703676458108606898144103467608647684513615423525127829590242883988821065895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogH0)) = N3.frac (-17254242612029183215691407375632405364255966360482064223055432925009499650252379926051529188679666244630153157249277792143359576) (59936356437988446185743174608807531810829211312162616703676458108606898144103467608647684513615423525127829590242883988821065895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37440478589489244580900919777548568546573764295461404269118911076938773975366421367846512847772494634797068737826987169568144147261386721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9004366720343198486108621274421270175629013927306555074809953293414319174868427531168527796478689583483261414681380228041792873057960263590804660183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34379733321 : Int) * (2726654073805698966010506688868309672938325305221833767413700464767142536869509186388940792291514210326585581514475742362038241 : Int) * (9004366720343198486108621274421270175629013927306555074809953293414319174868427531168527796478689583483261414681380228041792873057960263590804660183 : Int) = (93741639916058182021446663247379205843664354473872573670275761860468116780769136004211467422640711042309916608951383323530377359583928361 : Int) * 240498173623 * 37440478589489244580900919777548568546573764295461404269118911076938773975366421367846512847772494634797068737826987169568144147261386721 := rfl
  have hBridge32 : ((-q11EdgeS002G001082F02LogY) * q11EdgeS002G001082F02LogP6) = N3.frac (93741639916058182021446663247379205843664354473872573670275761860468116780769136004211467422640711042309916608951383323530377359583928361) (9004366720343198486108621274421270175629013927306555074809953293414319174868427531168527796478689583483261414681380228041792873057960263590804660183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (240498173623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34379733321 : Int) * (-34379733321 : Int) * (57839371515998652946129 : Int) = (1181966063223077689041 : Int) * 240498173623 * 240498173623 := rfl
  have hBridge37 : (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) = N3.frac (1181966063223077689041) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G001082F02LogY ^ 2) = (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogY) := pow_two q11EdgeS002G001082F02LogY
  have hBridge39 : (q11EdgeS002G001082F02LogY ^ 2) = N3.frac (1181966063223077689041) (57839371515998652946129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57839371515998652946129 - (1181966063223077689041 : Int) * 1) * (57839371515998652946129 : Int) = (56657405452775575257088 : Int) * 1 * 57839371515998652946129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G001082F02LogY ^ 2)) = N3.frac (56657405452775575257088) (57839371515998652946129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9004366720343198486108621274421270175629013927306555074809953293414319174868427531168527796478689583483261414681380228041792873057960263590804660183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57839371515998652946129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8820359605374511807507648932033561651130144324550329655281443182747664288693227388560893506157765385850726622233810703831039595682640822440376139776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56657405452775575257088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (93741639916058182021446663247379205843664354473872573670275761860468116780769136004211467422640711042309916608951383323530377359583928361 : Int) * 57839371515998652946129 * (8820359605374511807507648932033561651130144324550329655281443182747664288693227388560893506157765385850726622233810703831039595682640822440376139776 : Int) = (93741639916058182021446663247379205843664354473872573670275761860468116780769136004211467422640711042309916608951383323530377359583928361 : Int) * 9004366720343198486108621274421270175629013927306555074809953293414319174868427531168527796478689583483261414681380228041792873057960263590804660183 * (56657405452775575257088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G001082F02LogY) * q11EdgeS002G001082F02LogP6) / ((1 : Rat) - (q11EdgeS002G001082F02LogY ^ 2))) = N3.frac (93741639916058182021446663247379205843664354473872573670275761860468116780769136004211467422640711042309916608951383323530377359583928361) (8820359605374511807507648932033561651130144324550329655281443182747664288693227388560893506157765385850726622233810703831039595682640822440376139776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8820359605374511807507648932033561651130144324550329655281443182747664288693227388560893506157765385850726622233810703831039595682640822440376139776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4410179802687255903753824466016780825565072162275164827640721591373832144346613694280446753078882692925363311116905351915519797841320411220188069888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (93741639916058182021446663247379205843664354473872573670275761860468116780769136004211467422640711042309916608951383323530377359583928361 : Int) * (4410179802687255903753824466016780825565072162275164827640721591373832144346613694280446753078882692925363311116905351915519797841320411220188069888 : Int) = (93741639916058182021446663247379205843664354473872573670275761860468116780769136004211467422640711042309916608951383323530377359583928361 : Int) * 1 * 8820359605374511807507648932033561651130144324550329655281443182747664288693227388560893506157765385850726622233810703831039595682640822440376139776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G001082F02LogY) * q11EdgeS002G001082F02LogP6) / ((1 : Rat) - (q11EdgeS002G001082F02LogY ^ 2)))) = N3.frac (93741639916058182021446663247379205843664354473872573670275761860468116780769136004211467422640711042309916608951383323530377359583928361) (4410179802687255903753824466016780825565072162275164827640721591373832144346613694280446753078882692925363311116905351915519797841320411220188069888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G001082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G001082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G001082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G001082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((824473761209 : Int) * 137438953472 - (103059220151 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G001082F02LogUp - q11EdgeS002G001082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824473761208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (103059220151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (824473761208 : Int) = (1 : Int) * 1099511627776 * (103059220151 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G001082F02LogUp - q11EdgeS002G001082F02LogDown) / q11EdgeS002G001082F02LogDown) = N3.frac (1) (824473761208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (59936356437988446185743174608807531810829211312162616703676458108606898144103467608647684513615423525127829590242883988821065895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4410179802687255903753824466016780825565072162275164827640721591373832144346613694280446753078882692925363311116905351915519797841320411220188069888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17254242612029183215691407375632405364255966360482064223055432925009499650252379926051529188679666244630153157249277792143359576 : Int) * 4410179802687255903753824466016780825565072162275164827640721591373832144346613694280446753078882692925363311116905351915519797841320411220188069888 - (93741639916058182021446663247379205843664354473872573670275761860468116780769136004211467422640711042309916608951383323530377359583928361 : Int) * 59936356437988446185743174608807531810829211312162616703676458108606898144103467608647684513615423525127829590242883988821065895) * (1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880 : Int) = (-488790309761237996146434647382045452082090332536246653600152833936587506818125558017763118528055277032363960462332973613474346140260557024293925756329 : Int) * 59936356437988446185743174608807531810829211312162616703676458108606898144103467608647684513615423525127829590242883988821065895 * 4410179802687255903753824466016780825565072162275164827640721591373832144346613694280446753078882692925363311116905351915519797841320411220188069888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082F02LogY) * q11EdgeS002G001082F02LogP6) / ((1 : Rat) - (q11EdgeS002G001082F02LogY ^ 2))))) = N3.frac (-488790309761237996146434647382045452082090332536246653600152833936587506818125558017763118528055277032363960462332973613474346140260557024293925756329) (1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G001082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (32385239105884428461937378300027096134997420930403489277680927518442637931317258306464614866931339965367600913620158395528318827989737669368217600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-488790309761237996146434647382045452082090332536246653600152833936587506818125558017763118528055277032363960462332973613474346140260557024293925756329 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880) * (32385239105884428461937378300027096134997420930403489277680927518442637931317258306464614866931339965367600913620158395528318827989737669368217600000000000000000000 : Int) = (102915750599466421977384786446788262291358992377085117198337430488702030992324322702581891490885152467486235051189792677430972121386548850906397225812250252999472571 : Int) * 1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082F02LogY) * q11EdgeS002G001082F02LogP6) / ((1 : Rat) - (q11EdgeS002G001082F02LogY ^ 2))))) + ((q11EdgeS002G001082F02LogK : Rat) * L2.lo)) = N3.frac (102915750599466421977384786446788262291358992377085117198337430488702030992324322702581891490885152467486235051189792677430972121386548850906397225812250252999472571) (32385239105884428461937378300027096134997420930403489277680927518442637931317258306464614866931339965367600913620158395528318827989737669368217600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (59936356437988446185743174608807531810829211312162616703676458108606898144103467608647684513615423525127829590242883988821065895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4410179802687255903753824466016780825565072162275164827640721591373832144346613694280446753078882692925363311116905351915519797841320411220188069888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17254242612029183215691407375632405364255966360482064223055432925009499650252379926051529188679666244630153157249277792143359576 : Int) * 4410179802687255903753824466016780825565072162275164827640721591373832144346613694280446753078882692925363311116905351915519797841320411220188069888 + (93741639916058182021446663247379205843664354473872573670275761860468116780769136004211467422640711042309916608951383323530377359583928361 : Int) * 59936356437988446185743174608807531810829211312162616703676458108606898144103467608647684513615423525127829590242883988821065895) * (1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880 : Int) = (-488790309689056933411069847225531521381608344036625100655270952210475170185565108096570883804812447116930612959754337824581780981142166457414300918359 : Int) * 59936356437988446185743174608807531810829211312162616703676458108606898144103467608647684513615423525127829590242883988821065895 * 4410179802687255903753824466016780825565072162275164827640721591373832144346613694280446753078882692925363311116905351915519797841320411220188069888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082F02LogY) * q11EdgeS002G001082F02LogP6) / ((1 : Rat) - (q11EdgeS002G001082F02LogY ^ 2))))) = N3.frac (-488790309689056933411069847225531521381608344036625100655270952210475170185565108096570883804812447116930612959754337824581780981142166457414300918359) (1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824473761208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-488790309689056933411069847225531521381608344036625100655270952210475170185565108096570883804812447116930612959754337824581780981142166457414300918359 : Int) * 824473761208 + (1 : Int) * 1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880) * (1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880 : Int) = (-488790309686997535885129371798382538370407976495137171685453258724266580501232462947379463895857750062753781673661433326105346841712498396495213158999 : Int) * 1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880 * 824473761208 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082F02LogY) * q11EdgeS002G001082F02LogP6) / ((1 : Rat) - (q11EdgeS002G001082F02LogY ^ 2))))) + ((q11EdgeS002G001082F02LogUp - q11EdgeS002G001082F02LogDown) / q11EdgeS002G001082F02LogDown)) = N3.frac (-488790309686997535885129371798382538370407976495137171685453258724266580501232462947379463895857750062753781673661433326105346841712498396495213158999) (1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G001082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (32385239105884428461937378300027096134997420930403489277680927518442637931317258306464614866931339965367600913620158395528318827989737669368217600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-488790309686997535885129371798382538370407976495137171685453258724266580501232462947379463895857750062753781673661433326105346841712498396495213158999 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880) * (32385239105884428461937378300027096134997420930403489277680927518442637931317258306464614866931339965367600913620158395528318827989737669368217600000000000000000000 : Int) = (102915750600882446381334426181129614397957054284628142882768741888632996770867823300226283151767430115097853833011012874560227867702468754284618512741848904725219909 : Int) * 1697919224034593522945222419416460617842552782475938458641677812678925375573446272297971999935369836776264874780008560487475122168908358319772406906880 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082F02LogY) * q11EdgeS002G001082F02LogP6) / ((1 : Rat) - (q11EdgeS002G001082F02LogY ^ 2))))) + ((q11EdgeS002G001082F02LogUp - q11EdgeS002G001082F02LogDown) / q11EdgeS002G001082F02LogDown)) + ((q11EdgeS002G001082F02LogK : Rat) * L2.hi)) = N3.frac (102915750600882446381334426181129614397957054284628142882768741888632996770867823300226283151767430115097853833011012874560227867702468754284618512741848904725219909) (32385239105884428461937378300027096134997420930403489277680927518442637931317258306464614866931339965367600913620158395528318827989737669368217600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (32385239105884428461937378300027096134997420930403489277680927518442637931317258306464614866931339965367600913620158395528318827989737669368217600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3494093839957 : Int) * 32385239105884428461937378300027096134997420930403489277680927518442637931317258306464614866931339965367600913620158395528318827989737669368217600000000000000000000 ≤ (102915750599466421977384786446788262291358992377085117198337430488702030992324322702581891490885152467486235051189792677430972121386548850906397225812250252999472571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2849466185809645595264307701433532699021313204092548805393567934774713172326153744901219937033146659674921923977903636555925019148058607727276236917913009673732096 rfl
  have hInt115 : (102915750599466421977384786446788262291358992377085117198337430488702030992324322702581891490885152467486235051189792677430972121386548850906397225812250252999472571 : Int) * 1099511627776 < ((3494093839957 : Int)+1) * 32385239105884428461937378300027096134997420930403489277680927518442637931317258306464614866931339965367600913620158395528318827989737669368217600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29535772920074782866673070598593563435976107726310940472287359583667924758991104561563394929898193305692678989642254758972393808841679061640941363082086990326267903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082F02LogY) * q11EdgeS002G001082F02LogP6) / ((1 : Rat) - (q11EdgeS002G001082F02LogY ^ 2))))) + ((q11EdgeS002G001082F02LogK : Rat) * L2.lo))) = N3.frac (3494093839957) 1099511627776 := root129_rdn_cert (3494093839957 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (32385239105884428461937378300027096134997420930403489277680927518442637931317258306464614866931339965367600913620158395528318827989737669368217600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3494093840006 : Int)-1) * 32385239105884428461937378300027096134997420930403489277680927518442637931317258306464614866931339965367600913620158395528318827989737669368217600000000000000000000 < (102915750600882446381334426181129614397957054284628142882768741888632996770867823300226283151767430115097853833011012874560227867702468754284618512741848904725219909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5293286460565627256698411254534635948596891589972761677150564243643569010311661288552986960159913772654094834325888554415429381865379057549398110269280144152592383 rfl
  have hInt119 : (102915750600882446381334426181129614397957054284628142882768741888632996770867823300226283151767430115097853833011012874560227867702468754284618512741848904725219909 : Int) * 1099511627776 ≤ (3494093840006 : Int) * 32385239105884428461937378300027096134997420930403489277680927518442637931317258306464614866931339965367600913620158395528318827989737669368217600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27091952645318801205238967045492460186400529340430727600530363274799068921005597017911627906771426192713506079294269841112889446124358611818819489730719855847407616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082F02LogY) * q11EdgeS002G001082F02LogP6) / ((1 : Rat) - (q11EdgeS002G001082F02LogY ^ 2))))) + ((q11EdgeS002G001082F02LogUp - q11EdgeS002G001082F02LogDown) / q11EdgeS002G001082F02LogDown)) + ((q11EdgeS002G001082F02LogK : Rat) * L2.hi))) = N3.frac (3494093840006) 1099511627776 := root129_rup_cert (3494093840006 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G001082F02LogPositive.lo = N3.frac (3494093839957) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G001082F02LogPositive.hi = N3.frac (1747046920003) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3494093839957 : Int) * 1099511627776 = (3494093839957 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082F02LogY) * q11EdgeS002G001082F02LogP6) / ((1 : Rat) - (q11EdgeS002G001082F02LogY ^ 2))))) + ((q11EdgeS002G001082F02LogK : Rat) * L2.lo))) = q11EdgeS002G001082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3494093840006 : Int) * 549755813888 = (1747046920003 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G001082F02LogY * q11EdgeS002G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082F02LogY) * q11EdgeS002G001082F02LogP6) / ((1 : Rat) - (q11EdgeS002G001082F02LogY ^ 2))))) + ((q11EdgeS002G001082F02LogUp - q11EdgeS002G001082F02LogDown) / q11EdgeS002G001082F02LogDown)) + ((q11EdgeS002G001082F02LogK : Rat) * L2.hi))) = q11EdgeS002G001082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G001082F02LogValue : QI := ⟨((3494093839957 : Rat) / 1099511627776), ((1747046920003 : Rat) / 549755813888)⟩
theorem q11EdgeS002G001082F02LogValue_exact : logI q11EdgeS002G001082F02LogArgument = q11EdgeS002G001082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082F02LogArgument q11EdgeS002G001082F02LogK q11EdgeS002G001082F02LogPositive q11EdgeS002G001082F02LogValue q11EdgeS002G001082F02LogK_exact q11EdgeS002G001082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F02LogArgument = N3.frac (604593108656590385358801161082363789856937561) (25196267012908894844929516528876464025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25196267012908894844929516528876464025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25196267012908894844929516528876464024999999 rfl
  have hInt7 : (0 : Int) * 25196267012908894844929516528876464025000000 < (604593108656590385358801161082363789856937561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604593108656590385358801161082363789856937560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082F02LogPositive.lo = N3.frac (3494093839957) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G001082F02LogPositive.hi = N3.frac (1747046920003) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G001082F02LogValue.lo = N3.frac (3494093839957) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G001082F02LogValue.hi = N3.frac (1747046920003) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3494093839957 : Int) * 1099511627776 = (3494093839957 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G001082F02LogPositive.lo = q11EdgeS002G001082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1747046920003 : Int) * 549755813888 = (1747046920003 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G001082F02LogPositive.hi = q11EdgeS002G001082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082F02AtanMagnitude : Rat := ((24578028660230034300581 : Rat) / 716669961350000000000)
def q11EdgeS002G001082F02AtanReduced : Rat := ((716669961350000000000 : Rat) / 24578028660230034300581)
def q11EdgeS002G001082F02AtanRatio : Rat := ((716669961350000000000 : Rat) / 24578028660230034300581)
def q11EdgeS002G001082F02AtanDown : Rat := ((32060624823 : Rat) / 1099511627776)
def q11EdgeS002G001082F02AtanUp : Rat := ((4007578103 : Rat) / 137438953472)
def q11EdgeS002G001082F02AtanIndex : Nat := 0
theorem q11EdgeS002G001082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082F02AtanArgument = q11EdgeS002G001082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082F02AtanArgument = N3.frac (24578028660230034300581) (716669961350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (0 : Int) * 716669961350000000000 ≤ (24578028660230034300581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24578028660230034300581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082F02AtanMagnitude = N3.frac (24578028660230034300581) (716669961350000000000) := rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24578028660230034300581 : Int) * 716669961350000000000 = (24578028660230034300581 : Int) * 716669961350000000000 := rfl
  have hBridge11 : q11EdgeS002G001082F02AtanArgument = q11EdgeS002G001082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082F02AtanMagnitude = q11EdgeS002G001082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G001082F02AtanMagnitude = N3.frac (24578028660230034300581) (716669961350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (1 : Int) * 716669961350000000000 < (24578028660230034300581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23861358698880034300580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24578028660230034300581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24578028660230034300581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 716669961350000000000 * (24578028660230034300581 : Int) = (716669961350000000000 : Int) * 1 * (24578028660230034300581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082F02AtanMagnitude) = N3.frac (716669961350000000000) (24578028660230034300581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082F02AtanReduced = N3.frac (716669961350000000000) (24578028660230034300581) := rfl
  have hInt14 : (24578028660230034300581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24578028660230034300581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (716669961350000000000 : Int) * 24578028660230034300581 = (716669961350000000000 : Int) * 24578028660230034300581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082F02AtanMagnitude) = q11EdgeS002G001082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082F02AtanIndex_exact : atIdx q11EdgeS002G001082F02AtanReduced = q11EdgeS002G001082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G001082F02AtanReduced = N3.frac (716669961350000000000) (24578028660230034300581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24578028660230034300581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24578028660230034300580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (716669961350000000000 : Int) * 8 < (1 : Int) * 24578028660230034300581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18844668969430034300580 rfl
  have hBridge13 : q11EdgeS002G001082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G001082F02AtanIndex]
theorem q11EdgeS002G001082F02AtanRatio_exact : (q11EdgeS002G001082F02AtanReduced - (q11EdgeS002G001082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082F02AtanReduced * ((q11EdgeS002G001082F02AtanIndex : Rat) / 4)) = q11EdgeS002G001082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G001082F02AtanReduced = N3.frac (716669961350000000000) (24578028660230034300581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G001082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G001082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G001082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24578028660230034300581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24578028660230034300581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((716669961350000000000 : Int) * 1 - (0 : Int) * 24578028660230034300581) * (24578028660230034300581 : Int) = (716669961350000000000 : Int) * 24578028660230034300581 * 1 := rfl
  have hBridge16 : (q11EdgeS002G001082F02AtanReduced - ((q11EdgeS002G001082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (716669961350000000000) (24578028660230034300581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24578028660230034300581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (716669961350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24578028660230034300581 * 1 := rfl
  have hBridge22 : (q11EdgeS002G001082F02AtanReduced * ((q11EdgeS002G001082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082F02AtanReduced * ((q11EdgeS002G001082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24578028660230034300581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24578028660230034300581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (716669961350000000000 : Int) * 1 * (24578028660230034300581 : Int) = (716669961350000000000 : Int) * 24578028660230034300581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082F02AtanReduced - ((q11EdgeS002G001082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082F02AtanReduced * ((q11EdgeS002G001082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (716669961350000000000) (24578028660230034300581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082F02AtanRatio = N3.frac (716669961350000000000) (24578028660230034300581) := rfl
  have hInt35 : (24578028660230034300581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24578028660230034300581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (716669961350000000000 : Int) * 24578028660230034300581 = (716669961350000000000 : Int) * 24578028660230034300581 := rfl
  have hBridge38 : ((q11EdgeS002G001082F02AtanReduced - ((q11EdgeS002G001082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082F02AtanReduced * ((q11EdgeS002G001082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082F02AtanDown_exact : rdn q11EdgeS002G001082F02AtanRatio = q11EdgeS002G001082F02AtanDown := by
  have hBridge1 : q11EdgeS002G001082F02AtanRatio = N3.frac (716669961350000000000) (24578028660230034300581) := rfl
  have hInt2 : 0 < (24578028660230034300581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32060624823 : Int) * 24578028660230034300581 ≤ (716669961350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17525035870251348077837 rfl
  have hInt4 : (716669961350000000000 : Int) * 1099511627776 < ((32060624823 : Int)+1) * 24578028660230034300581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7052992789978686222743 rfl
  have hBridge5 : (rdn q11EdgeS002G001082F02AtanRatio) = N3.frac (32060624823) 1099511627776 := root129_rdn_cert (32060624823 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082F02AtanDown = N3.frac (32060624823) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32060624823 : Int) * 1099511627776 = (32060624823 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082F02AtanRatio) = q11EdgeS002G001082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082F02AtanUp_exact : rup q11EdgeS002G001082F02AtanRatio = q11EdgeS002G001082F02AtanUp := by
  have hBridge1 : q11EdgeS002G001082F02AtanRatio = N3.frac (716669961350000000000) (24578028660230034300581) := rfl
  have hInt2 : 0 < (24578028660230034300581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32060624824 : Int)-1) * 24578028660230034300581 < (716669961350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17525035870251348077836 rfl
  have hInt4 : (716669961350000000000 : Int) * 1099511627776 ≤ (32060624824 : Int) * 24578028660230034300581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7052992789978686222744 rfl
  have hBridge5 : (rup q11EdgeS002G001082F02AtanRatio) = N3.frac (32060624824) 1099511627776 := root129_rup_cert (32060624824 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082F02AtanUp = N3.frac (4007578103) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32060624824 : Int) * 137438953472 = (4007578103 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082F02AtanRatio) = q11EdgeS002G001082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082F02AtanH0 : Rat := ((993884584956339518992100363857293626728400195770834797880642663529455352418081653329352353223743172324217802874284425983917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G001082F02AtanH1 : Rat := ((821935741287381811298743229925095159212927834861870395811110740824886711189819025592285003518757801 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G001082F02AtanH2 : Rat := ((135964654638121240863219278682739403977720335176254148707157729254385014157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G001082F02AtanH3 : Rat := ((16065893972811664406969363478584604548545681719911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G001082F02AtanH4 : Rat := ((13288933062784550447735975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G001082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082F02AtanP1 : Rat := ((1027883664041163781329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G001082F02AtanP2 : Rat := ((1056544826802688052754789075805301729006241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G001082F02AtanP3 : Rat := ((1086005167797683780929409918018926245410437522898702521000274289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G001082F02AtanP4 : Rat := ((1116286971043522094704482999562101700728578601729656488178617501974591217181416950081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G001082F02AtanP5 : Rat := ((1147413141917627986946246281263998858755495199822326258072998205237840739563468905939183171839508392837649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G001082F02AtanP6 : Rat := ((1179407224483275305079169880817039446628747564869701624634078372404707449870788118226357232798306912247192165431565213234455521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G001082F02AtanH6_exact : hsum (-q11EdgeS002G001082F02AtanDown ^ 2) 6 0 = q11EdgeS002G001082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G001082F02AtanDown = N3.frac (32060624823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32060624823 : Int) * (32060624823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1027883664041163781329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F02AtanDown ^ 2) = (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) := pow_two q11EdgeS002G001082F02AtanDown
  have hBridge8 : (q11EdgeS002G001082F02AtanDown ^ 2) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F02AtanDown ^ 2)) = N3.frac (-1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082F02AtanH5_exact : hsum (-q11EdgeS002G001082F02AtanDown ^ 2) 5 1 = q11EdgeS002G001082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G001082F02AtanDown = N3.frac (32060624823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32060624823 : Int) * (32060624823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1027883664041163781329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F02AtanDown ^ 2) = (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) := pow_two q11EdgeS002G001082F02AtanDown
  have hBridge8 : (q11EdgeS002G001082F02AtanDown ^ 2) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F02AtanDown ^ 2)) = N3.frac (-1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1027883664041163781329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH6)) = q11EdgeS002G001082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F02AtanDown ^ 2) 5 0 q11EdgeS002G001082F02AtanH6 q11EdgeS002G001082F02AtanH5 q11EdgeS002G001082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_84ef7d81afa4ea8b : q11EdgeS002G001082F02AtanH4 = N3.frac (13288933062784550447735975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F02AtanH4_exact : hsum (-q11EdgeS002G001082F02AtanDown ^ 2) 4 2 = q11EdgeS002G001082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G001082F02AtanDown = N3.frac (32060624823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32060624823 : Int) * (32060624823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1027883664041163781329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F02AtanDown ^ 2) = (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) := pow_two q11EdgeS002G001082F02AtanDown
  have hBridge8 : (q11EdgeS002G001082F02AtanDown ^ 2) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F02AtanDown ^ 2)) = N3.frac (-1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F02AtanH4 = N3.frac (13288933062784550447735975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84ef7d81afa4ea8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1027883664041163781329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1027883664041163781329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH5) = N3.frac (-1027883664041163781329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1027883664041163781329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288933062784550447735975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH5)) = N3.frac (13288933062784550447735975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288933062784550447735975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288933062784550447735975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH5)) = q11EdgeS002G001082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F02AtanDown ^ 2) 4 1 q11EdgeS002G001082F02AtanH5 q11EdgeS002G001082F02AtanH4 q11EdgeS002G001082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_03ef3cce9a224a31 : q11EdgeS002G001082F02AtanH3 = N3.frac (16065893972811664406969363478584604548545681719911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F02AtanH3_exact : hsum (-q11EdgeS002G001082F02AtanDown ^ 2) 3 3 = q11EdgeS002G001082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G001082F02AtanDown = N3.frac (32060624823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32060624823 : Int) * (32060624823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1027883664041163781329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F02AtanDown ^ 2) = (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) := pow_two q11EdgeS002G001082F02AtanDown
  have hBridge8 : (q11EdgeS002G001082F02AtanDown ^ 2) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F02AtanDown ^ 2)) = N3.frac (-1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F02AtanH3 = N3.frac (16065893972811664406969363478584604548545681719911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03ef3cce9a224a31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F02AtanH4 = N3.frac (13288933062784550447735975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84ef7d81afa4ea8b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1027883664041163781329 : Int) * (13288933062784550447735975 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1517719689752527610167097327786952524225178975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH4) = N3.frac (-1517719689752527610167097327786952524225178975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1517719689752527610167097327786952524225178975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16065893972811664406969363478584604548545681719911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH4)) = N3.frac (16065893972811664406969363478584604548545681719911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16065893972811664406969363478584604548545681719911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16065893972811664406969363478584604548545681719911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH4)) = q11EdgeS002G001082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F02AtanDown ^ 2) 3 2 q11EdgeS002G001082F02AtanH4 q11EdgeS002G001082F02AtanH3 q11EdgeS002G001082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3c2ae435611311b4 : q11EdgeS002G001082F02AtanH2 = N3.frac (135964654638121240863219278682739403977720335176254148707157729254385014157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F02AtanH2_exact : hsum (-q11EdgeS002G001082F02AtanDown ^ 2) 2 4 = q11EdgeS002G001082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G001082F02AtanDown = N3.frac (32060624823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32060624823 : Int) * (32060624823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1027883664041163781329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F02AtanDown ^ 2) = (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) := pow_two q11EdgeS002G001082F02AtanDown
  have hBridge8 : (q11EdgeS002G001082F02AtanDown ^ 2) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F02AtanDown ^ 2)) = N3.frac (-1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F02AtanH2 = N3.frac (135964654638121240863219278682739403977720335176254148707157729254385014157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c2ae435611311b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F02AtanH3 = N3.frac (16065893972811664406969363478584604548545681719911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03ef3cce9a224a31
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1027883664041163781329 : Int) * (16065893972811664406969363478584604548545681719911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-16513869962870502938925774893064348199184976633702213641189649029341719 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH3) = N3.frac (-16513869962870502938925774893064348199184976633702213641189649029341719) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-16513869962870502938925774893064348199184976633702213641189649029341719 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135964654638121240863219278682739403977720335176254148707157729254385014157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH3)) = N3.frac (135964654638121240863219278682739403977720335176254148707157729254385014157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135964654638121240863219278682739403977720335176254148707157729254385014157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135964654638121240863219278682739403977720335176254148707157729254385014157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH3)) = q11EdgeS002G001082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F02AtanDown ^ 2) 2 3 q11EdgeS002G001082F02AtanH3 q11EdgeS002G001082F02AtanH2 q11EdgeS002G001082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cc30e93d3484c218 : q11EdgeS002G001082F02AtanH1 = N3.frac (821935741287381811298743229925095159212927834861870395811110740824886711189819025592285003518757801) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F02AtanH1_exact : hsum (-q11EdgeS002G001082F02AtanDown ^ 2) 1 5 = q11EdgeS002G001082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G001082F02AtanDown = N3.frac (32060624823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32060624823 : Int) * (32060624823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1027883664041163781329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F02AtanDown ^ 2) = (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) := pow_two q11EdgeS002G001082F02AtanDown
  have hBridge8 : (q11EdgeS002G001082F02AtanDown ^ 2) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F02AtanDown ^ 2)) = N3.frac (-1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F02AtanH1 = N3.frac (821935741287381811298743229925095159212927834861870395811110740824886711189819025592285003518757801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc30e93d3484c218
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F02AtanH2 = N3.frac (135964654638121240863219278682739403977720335176254148707157729254385014157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c2ae435611311b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1027883664041163781329 : Int) * (135964654638121240863219278682739403977720335176254148707157729254385014157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-139755847389523474446708983394134969704468748480306872833426062222627745242528722185133317274653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH2) = N3.frac (-139755847389523474446708983394134969704468748480306872833426062222627745242528722185133317274653) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-139755847389523474446708983394134969704468748480306872833426062222627745242528722185133317274653 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821935741287381811298743229925095159212927834861870395811110740824886711189819025592285003518757801 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH2)) = N3.frac (821935741287381811298743229925095159212927834861870395811110740824886711189819025592285003518757801) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821935741287381811298743229925095159212927834861870395811110740824886711189819025592285003518757801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821935741287381811298743229925095159212927834861870395811110740824886711189819025592285003518757801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH2)) = q11EdgeS002G001082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F02AtanDown ^ 2) 1 4 q11EdgeS002G001082F02AtanH2 q11EdgeS002G001082F02AtanH1 q11EdgeS002G001082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b823d033df039a6b : q11EdgeS002G001082F02AtanH0 = N3.frac (993884584956339518992100363857293626728400195770834797880642663529455352418081653329352353223743172324217802874284425983917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F02AtanH0_exact : hsum (-q11EdgeS002G001082F02AtanDown ^ 2) 0 6 = q11EdgeS002G001082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G001082F02AtanDown = N3.frac (32060624823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32060624823 : Int) * (32060624823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1027883664041163781329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F02AtanDown ^ 2) = (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) := pow_two q11EdgeS002G001082F02AtanDown
  have hBridge8 : (q11EdgeS002G001082F02AtanDown ^ 2) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F02AtanDown ^ 2)) = N3.frac (-1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F02AtanH0 = N3.frac (993884584956339518992100363857293626728400195770834797880642663529455352418081653329352353223743172324217802874284425983917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b823d033df039a6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F02AtanH1 = N3.frac (821935741287381811298743229925095159212927834861870395811110740824886711189819025592285003518757801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc30e93d3484c218
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1027883664041163781329 : Int) * (821935741287381811298743229925095159212927834861870395811110740824886711189819025592285003518757801 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-281618107120288025428517363865944888536534468416254559161188738693982058402206603061107789109892778604918335223358965843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH1) = N3.frac (-281618107120288025428517363865944888536534468416254559161188738693982058402206603061107789109892778604918335223358965843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-281618107120288025428517363865944888536534468416254559161188738693982058402206603061107789109892778604918335223358965843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993884584956339518992100363857293626728400195770834797880642663529455352418081653329352353223743172324217802874284425983917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH1)) = N3.frac (993884584956339518992100363857293626728400195770834797880642663529455352418081653329352353223743172324217802874284425983917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993884584956339518992100363857293626728400195770834797880642663529455352418081653329352353223743172324217802874284425983917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993884584956339518992100363857293626728400195770834797880642663529455352418081653329352353223743172324217802874284425983917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082F02AtanDown ^ 2)) * q11EdgeS002G001082F02AtanH1)) = q11EdgeS002G001082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F02AtanDown ^ 2) 0 5 q11EdgeS002G001082F02AtanH1 q11EdgeS002G001082F02AtanH0 q11EdgeS002G001082F02AtanH1_exact hBridge33
theorem q11EdgeS002G001082F02AtanP0_exact : (q11EdgeS002G001082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G001082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b6a8018652df6644 : q11EdgeS002G001082F02AtanP1 = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F02AtanP1_exact : (q11EdgeS002G001082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G001082F02AtanP1 = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6a8018652df6644
  have hBridge2 : q11EdgeS002G001082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082F02AtanDown = N3.frac (32060624823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32060624823 : Int) * (32060624823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1027883664041163781329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F02AtanDown ^ 2) = (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) := pow_two q11EdgeS002G001082F02AtanDown
  have hBridge10 : (q11EdgeS002G001082F02AtanDown ^ 2) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1027883664041163781329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1027883664041163781329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F02AtanP0 * (q11EdgeS002G001082F02AtanDown ^ 2)) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1027883664041163781329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1027883664041163781329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F02AtanP0 * (q11EdgeS002G001082F02AtanDown ^ 2)) = q11EdgeS002G001082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F02AtanDown ^ 2) 0 q11EdgeS002G001082F02AtanP0 q11EdgeS002G001082F02AtanP1 q11EdgeS002G001082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0b5ea7f8a50dca02 : q11EdgeS002G001082F02AtanP2 = N3.frac (1056544826802688052754789075805301729006241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F02AtanP2_exact : (q11EdgeS002G001082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G001082F02AtanP2 = N3.frac (1056544826802688052754789075805301729006241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b5ea7f8a50dca02
  have hBridge2 : q11EdgeS002G001082F02AtanP1 = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6a8018652df6644
  have hBridge3 : q11EdgeS002G001082F02AtanDown = N3.frac (32060624823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32060624823 : Int) * (32060624823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1027883664041163781329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F02AtanDown ^ 2) = (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) := pow_two q11EdgeS002G001082F02AtanDown
  have hBridge10 : (q11EdgeS002G001082F02AtanDown ^ 2) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1027883664041163781329 : Int) * (1027883664041163781329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1056544826802688052754789075805301729006241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F02AtanP1 * (q11EdgeS002G001082F02AtanDown ^ 2)) = N3.frac (1056544826802688052754789075805301729006241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1056544826802688052754789075805301729006241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1056544826802688052754789075805301729006241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F02AtanP1 * (q11EdgeS002G001082F02AtanDown ^ 2)) = q11EdgeS002G001082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F02AtanDown ^ 2) 1 q11EdgeS002G001082F02AtanP1 q11EdgeS002G001082F02AtanP2 q11EdgeS002G001082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_deff616d53f79d9e : q11EdgeS002G001082F02AtanP3 = N3.frac (1086005167797683780929409918018926245410437522898702521000274289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F02AtanP3_exact : (q11EdgeS002G001082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G001082F02AtanP3 = N3.frac (1086005167797683780929409918018926245410437522898702521000274289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_deff616d53f79d9e
  have hBridge2 : q11EdgeS002G001082F02AtanP2 = N3.frac (1056544826802688052754789075805301729006241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b5ea7f8a50dca02
  have hBridge3 : q11EdgeS002G001082F02AtanDown = N3.frac (32060624823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32060624823 : Int) * (32060624823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1027883664041163781329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F02AtanDown ^ 2) = (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) := pow_two q11EdgeS002G001082F02AtanDown
  have hBridge10 : (q11EdgeS002G001082F02AtanDown ^ 2) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1056544826802688052754789075805301729006241 : Int) * (1027883664041163781329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1086005167797683780929409918018926245410437522898702521000274289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F02AtanP2 * (q11EdgeS002G001082F02AtanDown ^ 2)) = N3.frac (1086005167797683780929409918018926245410437522898702521000274289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1086005167797683780929409918018926245410437522898702521000274289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1086005167797683780929409918018926245410437522898702521000274289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F02AtanP2 * (q11EdgeS002G001082F02AtanDown ^ 2)) = q11EdgeS002G001082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F02AtanDown ^ 2) 2 q11EdgeS002G001082F02AtanP2 q11EdgeS002G001082F02AtanP3 q11EdgeS002G001082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6f340f5201db89ae : q11EdgeS002G001082F02AtanP4 = N3.frac (1116286971043522094704482999562101700728578601729656488178617501974591217181416950081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F02AtanP4_exact : (q11EdgeS002G001082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G001082F02AtanP4 = N3.frac (1116286971043522094704482999562101700728578601729656488178617501974591217181416950081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f340f5201db89ae
  have hBridge2 : q11EdgeS002G001082F02AtanP3 = N3.frac (1086005167797683780929409918018926245410437522898702521000274289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_deff616d53f79d9e
  have hBridge3 : q11EdgeS002G001082F02AtanDown = N3.frac (32060624823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32060624823 : Int) * (32060624823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1027883664041163781329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F02AtanDown ^ 2) = (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) := pow_two q11EdgeS002G001082F02AtanDown
  have hBridge10 : (q11EdgeS002G001082F02AtanDown ^ 2) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1086005167797683780929409918018926245410437522898702521000274289 : Int) * (1027883664041163781329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1116286971043522094704482999562101700728578601729656488178617501974591217181416950081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F02AtanP3 * (q11EdgeS002G001082F02AtanDown ^ 2)) = N3.frac (1116286971043522094704482999562101700728578601729656488178617501974591217181416950081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1116286971043522094704482999562101700728578601729656488178617501974591217181416950081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1116286971043522094704482999562101700728578601729656488178617501974591217181416950081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F02AtanP3 * (q11EdgeS002G001082F02AtanDown ^ 2)) = q11EdgeS002G001082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F02AtanDown ^ 2) 3 q11EdgeS002G001082F02AtanP3 q11EdgeS002G001082F02AtanP4 q11EdgeS002G001082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b86a0bdb46f1c34c : q11EdgeS002G001082F02AtanP5 = N3.frac (1147413141917627986946246281263998858755495199822326258072998205237840739563468905939183171839508392837649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F02AtanP5_exact : (q11EdgeS002G001082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G001082F02AtanP5 = N3.frac (1147413141917627986946246281263998858755495199822326258072998205237840739563468905939183171839508392837649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b86a0bdb46f1c34c
  have hBridge2 : q11EdgeS002G001082F02AtanP4 = N3.frac (1116286971043522094704482999562101700728578601729656488178617501974591217181416950081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f340f5201db89ae
  have hBridge3 : q11EdgeS002G001082F02AtanDown = N3.frac (32060624823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32060624823 : Int) * (32060624823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1027883664041163781329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F02AtanDown ^ 2) = (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) := pow_two q11EdgeS002G001082F02AtanDown
  have hBridge10 : (q11EdgeS002G001082F02AtanDown ^ 2) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1116286971043522094704482999562101700728578601729656488178617501974591217181416950081 : Int) * (1027883664041163781329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1147413141917627986946246281263998858755495199822326258072998205237840739563468905939183171839508392837649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F02AtanP4 * (q11EdgeS002G001082F02AtanDown ^ 2)) = N3.frac (1147413141917627986946246281263998858755495199822326258072998205237840739563468905939183171839508392837649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1147413141917627986946246281263998858755495199822326258072998205237840739563468905939183171839508392837649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1147413141917627986946246281263998858755495199822326258072998205237840739563468905939183171839508392837649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F02AtanP4 * (q11EdgeS002G001082F02AtanDown ^ 2)) = q11EdgeS002G001082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F02AtanDown ^ 2) 4 q11EdgeS002G001082F02AtanP4 q11EdgeS002G001082F02AtanP5 q11EdgeS002G001082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_779507d53e06b91b : q11EdgeS002G001082F02AtanP6 = N3.frac (1179407224483275305079169880817039446628747564869701624634078372404707449870788118226357232798306912247192165431565213234455521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F02AtanP6_exact : (q11EdgeS002G001082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G001082F02AtanP6 = N3.frac (1179407224483275305079169880817039446628747564869701624634078372404707449870788118226357232798306912247192165431565213234455521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_779507d53e06b91b
  have hBridge2 : q11EdgeS002G001082F02AtanP5 = N3.frac (1147413141917627986946246281263998858755495199822326258072998205237840739563468905939183171839508392837649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b86a0bdb46f1c34c
  have hBridge3 : q11EdgeS002G001082F02AtanDown = N3.frac (32060624823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32060624823 : Int) * (32060624823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1027883664041163781329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F02AtanDown ^ 2) = (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanDown) := pow_two q11EdgeS002G001082F02AtanDown
  have hBridge10 : (q11EdgeS002G001082F02AtanDown ^ 2) = N3.frac (1027883664041163781329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1147413141917627986946246281263998858755495199822326258072998205237840739563468905939183171839508392837649 : Int) * (1027883664041163781329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1179407224483275305079169880817039446628747564869701624634078372404707449870788118226357232798306912247192165431565213234455521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F02AtanP5 * (q11EdgeS002G001082F02AtanDown ^ 2)) = N3.frac (1179407224483275305079169880817039446628747564869701624634078372404707449870788118226357232798306912247192165431565213234455521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1179407224483275305079169880817039446628747564869701624634078372404707449870788118226357232798306912247192165431565213234455521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1179407224483275305079169880817039446628747564869701624634078372404707449870788118226357232798306912247192165431565213234455521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F02AtanP5 * (q11EdgeS002G001082F02AtanDown ^ 2)) = q11EdgeS002G001082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F02AtanDown ^ 2) 5 q11EdgeS002G001082F02AtanP5 q11EdgeS002G001082F02AtanP6 q11EdgeS002G001082F02AtanP5_exact hBridge19
def q11EdgeS002G001082F02AtanSeries : QI := ⟨((500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553 : Rat) / (5005 * 2 ^ 520)), ((500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G001082F02AtanShifted : QI := ⟨((500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553 : Rat) / (5005 * 2 ^ 520)), ((500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G001082F02AtanPositive : QI := ⟨((505145469581023803158052464968408248567351532771480774974519785936749401029740975162650365458531104120421181050565033013724876268609188603620325701498284891685700802126031173 : Rat) / (95462799072265625 * 2 ^ 520)), ((505145469581321814014859085983851545972241330223298637402539652152316288040159489716322150878956294569488639938448887020180354276292258218707903307610005456136819891805607611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G001082F02AtanValue : QI := ⟨((423764320797 : Rat) / 274877906944), ((847528641595 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_05d1b91498c38858 : q11EdgeS002G001082F02AtanSeries.lo = N3.frac (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3787597ed313038f : q11EdgeS002G001082F02AtanSeries.hi = N3.frac (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F02AtanSeries_exact : atser q11EdgeS002G001082F02AtanRatio = q11EdgeS002G001082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082F02AtanRatio q11EdgeS002G001082F02AtanDown q11EdgeS002G001082F02AtanUp q11EdgeS002G001082F02AtanH0 q11EdgeS002G001082F02AtanP6 q11EdgeS002G001082F02AtanSeries
    q11EdgeS002G001082F02AtanDown_exact q11EdgeS002G001082F02AtanUp_exact q11EdgeS002G001082F02AtanH0_exact q11EdgeS002G001082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F02AtanDown = N3.frac (32060624823) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G001082F02AtanUp = N3.frac (4007578103) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G001082F02AtanH0 = N3.frac (993884584956339518992100363857293626728400195770834797880642663529455352418081653329352353223743172324217802874284425983917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b823d033df039a6b
  have hBridge7 : q11EdgeS002G001082F02AtanP6 = N3.frac (1179407224483275305079169880817039446628747564869701624634078372404707449870788118226357232798306912247192165431565213234455521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_779507d53e06b91b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (32060624823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32060624823 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (32060624823 : Int) * (993884584956339518992100363857293626728400195770834797880642663529455352418081653329352353223743172324217802874284425983917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (31864560795648271153814012866390480078688243595608485740364319969545293063405361728771914650278604423594583894889804016062275568971691 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanH0) = N3.frac (31864560795648271153814012866390480078688243595608485740364319969545293063405361728771914650278604423594583894889804016062275568971691) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32060624823 : Int) * (1179407224483275305079169880817039446628747564869701624634078372404707449870788118226357232798306912247192165431565213234455521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (37812532537694029594364131861156726403955807843662358667346761358045801869380417685781407430718988343164811851086362183167872795461997783 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanP6) = N3.frac (37812532537694029594364131861156726403955807843662358667346761358045801869380417685781407430718988343164811851086362183167872795461997783) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (37812532537694029594364131861156726403955807843662358667346761358045801869380417685781407430718988343164811851086362183167872795461997783 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (37812532537694029594364131861156726403955807843662358667346761358045801869380417685781407430718988343164811851086362183167872795461997783 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanP6) / (13 : Rat)) = N3.frac (37812532537694029594364131861156726403955807843662358667346761358045801869380417685781407430718988343164811851086362183167872795461997783) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((31864560795648271153814012866390480078688243595608485740364319969545293063405361728771914650278604423594583894889804016062275568971691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (37812532537694029594364131861156726403955807843662358667346761358045801869380417685781407430718988343164811851086362183167872795461997783 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanH0) - ((q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanP6) / (13 : Rat))) = N3.frac (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((31864560795648271153814012866390480078688243595608485740364319969545293063405361728771914650278604423594583894889804016062275568971691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (37812532537694029594364131861156726403955807843662358667346761358045801869380417685781407430718988343164811851086362183167872795461997783 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (500784573595010465096473552360239448236077319383076813938235800883820928338299953712667581647236848992644360617730848144536911196199790613123879778048898373463 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanH0) + ((q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanP6) / (13 : Rat))) = N3.frac (500784573595010465096473552360239448236077319383076813938235800883820928338299953712667581647236848992644360617730848144536911196199790613123879778048898373463) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4007578103 : Int) * 1099511627776 - (32060624823 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G001082F02AtanUp - q11EdgeS002G001082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((500784573595010465096473552360239448236077319383076813938235800883820928338299953712667581647236848992644360617730848144536911196199790613123879778048898373463 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanH0) + ((q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G001082F02AtanUp - q11EdgeS002G001082F02AtanDown)) = N3.frac (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082F02AtanSeries.lo = N3.frac (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05d1b91498c38858
  have hBridge52 : q11EdgeS002G001082F02AtanSeries.hi = N3.frac (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3787597ed313038f
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanH0) - ((q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanP6) / (13 : Rat))) = q11EdgeS002G001082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanH0) + ((q11EdgeS002G001082F02AtanDown * q11EdgeS002G001082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G001082F02AtanUp - q11EdgeS002G001082F02AtanDown)) = q11EdgeS002G001082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1de14bd01dfcdb5e : q11EdgeS002G001082F02AtanShifted.lo = N3.frac (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fff8ea35ce55bc8d : q11EdgeS002G001082F02AtanShifted.hi = N3.frac (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F02AtanShifted_exact : atanS q11EdgeS002G001082F02AtanReduced = q11EdgeS002G001082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082F02AtanReduced q11EdgeS002G001082F02AtanRatio q11EdgeS002G001082F02AtanIndex q11EdgeS002G001082F02AtanSeries q11EdgeS002G001082F02AtanShifted
    q11EdgeS002G001082F02AtanIndex_exact q11EdgeS002G001082F02AtanRatio_exact q11EdgeS002G001082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F02AtanSeries.lo = N3.frac (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05d1b91498c38858
  have hBridge5 : q11EdgeS002G001082F02AtanSeries.hi = N3.frac (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3787597ed313038f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G001082F02AtanSeries.lo) = N3.frac (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G001082F02AtanSeries.hi) = N3.frac (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G001082F02AtanShifted.lo = N3.frac (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1de14bd01dfcdb5e
  have hBridge17 : q11EdgeS002G001082F02AtanShifted.hi = N3.frac (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fff8ea35ce55bc8d
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G001082F02AtanSeries.lo) = q11EdgeS002G001082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G001082F02AtanSeries.hi) = q11EdgeS002G001082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G001082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3517330a6cc612f2 : q11EdgeS002G001082F02AtanPositive.lo = N3.frac (505145469581023803158052464968408248567351532771480774974519785936749401029740975162650365458531104120421181050565033013724876268609188603620325701498284891685700802126031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad5a5268e22d3e4d : q11EdgeS002G001082F02AtanPositive.hi = N3.frac (505145469581321814014859085983851545972241330223298637402539652152316288040159489716322150878956294569488639938448887020180354276292258218707903307610005456136819891805607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F02AtanPositive_exact : atanP q11EdgeS002G001082F02AtanMagnitude = q11EdgeS002G001082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082F02AtanMagnitude q11EdgeS002G001082F02AtanReduced q11EdgeS002G001082F02AtanShifted q11EdgeS002G001082F02AtanPositive
    q11EdgeS002G001082F02AtanReduced_exact q11EdgeS002G001082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F02AtanMagnitude = N3.frac (24578028660230034300581) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (1 : Int) * 716669961350000000000 < (24578028660230034300581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23861358698880034300580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082F02AtanShifted.lo = N3.frac (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1de14bd01dfcdb5e
  have hBridge24 : q11EdgeS002G001082F02AtanShifted.hi = N3.frac (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fff8ea35ce55bc8d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (500784573610634816590805093478304342371192116743348547642273981493871008921224939265460508575938981038477137933385781934799551343791507731398717646006880704343 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505145469581023803158052464968408248567351532771480774974519785936749401029740975162650365458531104120421181050565033013724876268609188603620325701498284891685700802126031173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082F02AtanShifted.hi) = N3.frac (505145469581023803158052464968408248567351532771480774974519785936749401029740975162650365458531104120421181050565033013724876268609188603620325701498284891685700802126031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (500784573595010465067357902306215045448416937849986134607189828844200912164442947466972314207813927374592676896077227120300006070863291732084617725543160080553 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505145469581321814014859085983851545972241330223298637402539652152316288040159489716322150878956294569488639938448887020180354276292258218707903307610005456136819891805607611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082F02AtanShifted.lo) = N3.frac (505145469581321814014859085983851545972241330223298637402539652152316288040159489716322150878956294569488639938448887020180354276292258218707903307610005456136819891805607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082F02AtanPositive.lo = N3.frac (505145469581023803158052464968408248567351532771480774974519785936749401029740975162650365458531104120421181050565033013724876268609188603620325701498284891685700802126031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3517330a6cc612f2
  have hBridge46 : q11EdgeS002G001082F02AtanPositive.hi = N3.frac (505145469581321814014859085983851545972241330223298637402539652152316288040159489716322150878956294569488639938448887020180354276292258218707903307610005456136819891805607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad5a5268e22d3e4d
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (505145469581023803158052464968408248567351532771480774974519785936749401029740975162650365458531104120421181050565033013724876268609188603620325701498284891685700802126031173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505145469581023803158052464968408248567351532771480774974519785936749401029740975162650365458531104120421181050565033013724876268609188603620325701498284891685700802126031173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082F02AtanShifted.hi) = q11EdgeS002G001082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (505145469581321814014859085983851545972241330223298637402539652152316288040159489716322150878956294569488639938448887020180354276292258218707903307610005456136819891805607611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505145469581321814014859085983851545972241330223298637402539652152316288040159489716322150878956294569488639938448887020180354276292258218707903307610005456136819891805607611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082F02AtanShifted.lo) = q11EdgeS002G001082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082F02AtanValue_exact : atanI q11EdgeS002G001082F02AtanArgument = q11EdgeS002G001082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082F02AtanArgument q11EdgeS002G001082F02AtanMagnitude q11EdgeS002G001082F02AtanPositive q11EdgeS002G001082F02AtanValue
    q11EdgeS002G001082F02AtanMagnitude_exact q11EdgeS002G001082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F02AtanArgument = N3.frac (24578028660230034300581) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (0 : Int) * 716669961350000000000 ≤ (24578028660230034300581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24578028660230034300581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082F02AtanPositive.lo = N3.frac (505145469581023803158052464968408248567351532771480774974519785936749401029740975162650365458531104120421181050565033013724876268609188603620325701498284891685700802126031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3517330a6cc612f2
  have hBridge10 : q11EdgeS002G001082F02AtanPositive.hi = N3.frac (505145469581321814014859085983851545972241330223298637402539652152316288040159489716322150878956294569488639938448887020180354276292258218707903307610005456136819891805607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad5a5268e22d3e4d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1695057283188 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (505145469581023803158052464968408248567351532771480774974519785936749401029740975162650365458531104120421181050565033013724876268609188603620325701498284891685700802126031173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 285017663890200719034343300553266976718130050292051584637461189083887269034014666437599964935549262826124823852586019992440101917415702929663363567242868728901416527748661248 rfl
  have hInt13 : (505145469581023803158052464968408248567351532771480774974519785936749401029740975162650365458531104120421181050565033013724876268609188603620325701498284891685700802126031173 : Int) * 1099511627776 < ((1695057283188 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42648735960203082153976988099175698418755818516859200789816276862535723986093256506215371306273743304678933228582743115582545462827424914974822044453668871098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G001082F02AtanPositive.lo) = N3.frac (1695057283188) 1099511627776 := root129_rdn_cert (1695057283188 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1695057283190 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (505145469581321814014859085983851545972241330223298637402539652152316288040159489716322150878956294569488639938448887020180354276292258218707903307610005456136819891805607611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 285017666302165239790412975780082039724439029988095534353880570567795483929517648749670297382696399744456069437619093184198761338440797577648421887249801407319828135344603135 rfl
  have hInt17 : (505145469581321814014859085983851545972241330223298637402539652152316288040159489716322150878956294569488639938448887020180354276292258218707903307610005456136819891805607611 : Int) * 1099511627776 ≤ (1695057283190 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42648733548238561397907312872360635412446838820815251073396895378627509090590274194145038859126606386347687643549669923823886041802330266989763724446736192680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G001082F02AtanPositive.hi) = N3.frac (1695057283190) 1099511627776 := root129_rup_cert (1695057283190 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082F02AtanValue.lo = N3.frac (423764320797) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G001082F02AtanValue.hi = N3.frac (847528641595) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695057283188 : Int) * 274877906944 = (423764320797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082F02AtanPositive.lo) = q11EdgeS002G001082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695057283190 : Int) * 549755813888 = (847528641595 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082F02AtanPositive.hi) = q11EdgeS002G001082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082F02 : EV := ⟨⟨((3412618023281 : Rat) / 1099511627776), ((1706309011701 : Rat) / 549755813888)⟩, ⟨((3494093839957 : Rat) / 2199023255552), ((1747046920003 : Rat) / 1099511627776)⟩, ⟨((423764320797 : Rat) / 274877906944), ((847528641595 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G001082F02AtU_exact : edge q11EdgeS002G001082F02U q11EdgeS002G001082Y = q11EdgeS002G001082F02 := by
  refine q11Edge082_exact q11EdgeS002G001082F02U q11EdgeS002G001082Y q11EdgeS002G001082F02LogArgument q11EdgeS002G001082F02AtanArgument q11EdgeS002G001082F02LogValue q11EdgeS002G001082F02AtanValue q11EdgeS002G001082F02
    q11EdgeS002G001082F02LogArgument_exact q11EdgeS002G001082F02AtanArgument_exact q11EdgeS002G001082F02LogValue_exact q11EdgeS002G001082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F02U = N3.frac (24578028660230034300581) (5019588331019675845000) := rfl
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
  have hInt18 : (0 : Int) * 5019588331019675845000 ≤ (24578028660230034300581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24578028660230034300581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082F02LogValue.lo = N3.frac (3494093839957) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G001082F02LogValue.hi = N3.frac (1747046920003) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3494093839957 : Int) * (2199023255552 : Int) = (3494093839957 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F02LogValue.lo) = N3.frac (3494093839957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1747046920003 : Int) * (1099511627776 : Int) = (1747046920003 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F02LogValue.hi) = N3.frac (1747046920003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082F02AtanValue.lo = N3.frac (423764320797) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G001082F02AtanValue.hi = N3.frac (847528641595) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3494093839957 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1295070584405 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F02LogValue.lo) - (1 : Rat)) = N3.frac (1295070584405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2207638294641943560887927308288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24578028660230034300581 : Int) * (1295070584405 : Int) * (2207638294641943560887927308288000 : Int) = (6366056388105389940677326220207861 : Int) * 5019588331019675845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F02LogValue.lo) - (1 : Rat))) = N3.frac (6366056388105389940677326220207861) (2207638294641943560887927308288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2155896772111273008679616512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (423764320797 : Int) * (2155896772111273008679616512 : Int) = (474529936573585923743671875 : Int) * 1003917666203935169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082F02AtanValue.lo) = N3.frac (474529936573585923743671875) (2155896772111273008679616512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2207638294641943560887927308288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2155896772111273008679616512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2207638294641943560887927308288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6366056388105389940677326220207861 : Int) * 2155896772111273008679616512 + (474529936573585923743671875 : Int) * 2207638294641943560887927308288000) * (2207638294641943560887927308288000 : Int) = (6851975043156741926590846220207861 : Int) * 2207638294641943560887927308288000 * 2155896772111273008679616512 := rfl
  have hBridge57 : ((q11EdgeS002G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F02AtanValue.lo)) = N3.frac (6851975043156741926590846220207861) (2207638294641943560887927308288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1747046920003 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647535292227 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F02LogValue.hi) - (1 : Rat)) = N3.frac (647535292227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24578028660230034300581 : Int) * (647535292227 : Int) * (5519095736604858902219818270720000 : Int) = (15915140970865636553868951390883887 : Int) * 5019588331019675845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F02LogValue.hi) - (1 : Rat))) = N3.frac (15915140970865636553868951390883887) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (847528641595 : Int) * (4311793544222546017359233024 : Int) = (949059873148291644301953125 : Int) * 1003917666203935169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082F02AtanValue.hi) = N3.frac (949059873148291644301953125) (4311793544222546017359233024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15915140970865636553868951390883887 : Int) * 4311793544222546017359233024 + (949059873148291644301953125 : Int) * 5519095736604858902219818270720000) * (5519095736604858902219818270720000 : Int) = (17129937608495449858575451390883887 : Int) * 5519095736604858902219818270720000 * 4311793544222546017359233024 := rfl
  have hBridge77 : ((q11EdgeS002G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F02AtanValue.hi)) = N3.frac (17129937608495449858575451390883887) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2207638294641943560887927308288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3412618023281 : Int) * 2207638294641943560887927308288000 ≤ (6851975043156741926590846220207861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1369876785322869935028544928219136 rfl
  have hInt80 : (6851975043156741926590846220207861 : Int) * 1099511627776 < ((3412618023281 : Int)+1) * 2207638294641943560887927308288000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 837761509319073625859382380068863 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F02AtanValue.lo))) = N3.frac (3412618023281) 1099511627776 := root129_rdn_cert (3412618023281 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5519095736604858902219818270720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3412618023402 : Int)-1) * 5519095736604858902219818270720000 < (17129937608495449858575451390883887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4792970825788593070793529661325311 rfl
  have hInt84 : (17129937608495449858575451390883887 : Int) * 1099511627776 ≤ (3412618023402 : Int) * 5519095736604858902219818270720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 726124910816265831426288609394688 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F02AtanValue.hi))) = N3.frac (3412618023402) 1099511627776 := root129_rup_cert (3412618023402 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082F02.g.lo = N3.frac (3412618023281) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3412618023281 : Int) * 1099511627776 = (3412618023281 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F02AtanValue.lo))) = q11EdgeS002G001082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082F02.g.hi = N3.frac (1706309011701) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3412618023402 : Int) * 549755813888 = (1706309011701 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F02AtanValue.hi))) = q11EdgeS002G001082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082F02.l.lo = N3.frac (3494093839957) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3494093839957 : Int) * 2199023255552 = (3494093839957 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F02LogValue.lo) = q11EdgeS002G001082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082F02.l.hi = N3.frac (1747046920003) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1747046920003 : Int) * 1099511627776 = (1747046920003 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F02LogValue.hi) = q11EdgeS002G001082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082F02.a.lo = N3.frac (423764320797) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (423764320797 : Int) * 274877906944 = (423764320797 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G001082F02AtanValue.lo = q11EdgeS002G001082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082F02.a.hi = N3.frac (847528641595) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (847528641595 : Int) * 549755813888 = (847528641595 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G001082F02AtanValue.hi = q11EdgeS002G001082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082F02_exact : edge (q11EdgeS002G001082X + frequencyEdge 2) q11EdgeS002G001082Y = q11EdgeS002G001082F02 := by
  rw [q11EdgeS002G001082F02U_exact]
  exact q11EdgeS002G001082F02AtU_exact

end Li2Lean.P0.Q11Data
end
